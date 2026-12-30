"""Run from the checkout root with python3 -I -B ci/verify.py."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
MANIFEST = 'SHA256SUMS.txt'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
MAIN = 'ZarankiewiczK22.lean'
STATEMENTS = 'ci/Statements.lean'
CHECKS = 'ci/Checks.lean'
# Compilation order and the only permitted explicit imports.
IMPORTS = {MAIN: [], STATEMENTS: ['ZarankiewiczK22'], CHECKS: ['ci.Statements']}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def walk_error(error):
    raise error


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.', onerror=walk_error):
        if directory == '.':
            for entries in (dirs, names):
                if '.git' in entries:  # Also support the metadata file in a Git worktree.
                    entries.remove('.git')
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        for name in names:
            path = Path(directory, name)
            require(path.is_file(), f'not a regular file {path}')
            files.add(str(path))

    manifest = Path(MANIFEST).read_bytes()
    listed = set()
    for line in manifest.decode('utf-8').splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != MANIFEST,
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {MANIFEST}
    require(not missing, f'unlisted files {sorted(missing)}')
    required = {WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain', 'README.md'}
    require(required <= listed, f'missing gate files {sorted(required - listed)}')
    subprocess.run(['sha256sum', '--check', '--strict', MANIFEST], check=True)
    return listed, manifest


# The proof files use no string literals or quoted identifiers. Reject them
# in code so their contents cannot be mistaken for comment delimiters.
def audit_source(path, source):
    code = []
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            code.append(' ')
            i += 2
        elif source.startswith('-/', i):
            depth -= 1
            require(depth >= 0, f'{path} unmatched comment end')
            i += 2
        elif not depth and source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            if not depth:
                code.append(source[i])
            i += 1
    require(depth == 0, f'{path} unclosed comment')
    text = ''.join(code)
    forbidden = re.search(
        r'["«»#]|\b(?:sorry|sorryAx|admit|native_decide|bv_decide|axioms?|unsafe|partial|'
        r'opaque|extern|implemented_by|set_option|prelude|run_cmd|elab|macro|syntax)\b', text)
    if forbidden:
        raise SystemExit(f'{path} forbidden token {forbidden[0]}')
    imports = re.findall(r'\bimport\s+(\S+)', text)
    require(imports == IMPORTS[path], f'{path} unexpected imports {imports}')


# Read the module's own compiled constants, including private and generated
# declarations. Do not infer theorem names or dependencies from source text.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let data := env.header.moduleData[idx.toNat]!
  let mut thms : Array Json := #[]
  let mut defs : Array Json := #[]
  for name in data.constNames do
    let info ← getConstInfo name
    if info.isUnsafe then throwError "unsafe declaration {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"
    let row := toJson (name.toString, axs.map fun a => a.toString)
    match info with
    | .thmInfo _ => thms := thms.push row
    | .defnInfo _ => defs := defs.push row
    | .axiomInfo _ => throwError "custom axiom {name}"
    | _ => throwError "unexpected declaration {name}"
  let imports := data.imports.map fun i => i.module.toString
  let result := Json.arr #[toJson imports, Json.arr thms, Json.arr defs]
  IO.FS.writeFile "observed.json" result.compress
"""


def quiet(command, **kwargs):
    result = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, **kwargs)
    if result.returncode or result.stdout or result.stderr:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        raise SystemExit(f'{command} returned {result.returncode} or emitted diagnostics')


def compare(path, rows, expected):
    observed = unique(rows)
    require(isinstance(expected, dict), f'{path} expected a declaration map')
    for name in sorted(observed.keys() | expected.keys()):
        actual, wanted = observed.get(name), expected.get(name)
        require(isinstance(wanted, list) and set(wanted) <= STANDARD
                and len(wanted) == len(set(wanted)) and actual is not None
                and sorted(actual) == sorted(wanted),
                f'{path} {name} expected {wanted}, observed {actual}')
    return observed


def compile_proofs(contract, build):
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    version = subprocess.run(['lean', '--version'], env=env, cwd=build, timeout=60,
                             check=True, text=True, capture_output=True)
    require(version.stdout.startswith('Lean (version 4.37.1,') and not version.stderr,
            f'unexpected Lean version {version.stdout!r} {version.stderr!r}')
    print(version.stdout.strip(), flush=True)
    lean = ['lean', '-DautoImplicit=false', '-DwarningAsError=true']
    theorems = {}
    for path, imports in IMPORTS.items():
        source = Path(path).read_bytes()
        audit_source(path, source.decode('utf-8'))
        # A duplicate instance can have the right name and the same axioms.
        # Changes to either specification need explicit contract review.
        if path != MAIN:
            require(hashlib.sha256(source).hexdigest() == contract['spec_sha256'][path],
                    f'{path} differs from the reviewed specification')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(source)
        quiet([*lean, '-o', path[:-5] + '.olean', path], cwd=build, env=env, timeout=1200)

        probe = build / 'BackfillAudit.lean'
        probe.write_text(PROBE.replace('MODULE', path[:-5].replace('/', '.')), encoding='utf-8')
        result = build / 'observed.json'
        result.unlink(missing_ok=True)
        quiet([*lean, probe.name], cwd=build, env=env, timeout=240)
        deps, thms, defs = json.loads(result.read_bytes())
        # Lean 4.37.1 includes two implicit Init entries for these modules.
        require(deps == ['Init', 'Init', *imports], f'{path} compiled imports {deps}')
        theorems[path] = compare(path, thms, contract['proofs'][path])
        compare(path, defs, contract['definitions'][path])
        print(f'{path} exact axiom sets matched for {len(thms)} theorems and '
              f'{len(defs)} definitions', flush=True)
    return theorems


def coverage(theorems):
    readme = Path('README.md').read_text(encoding='utf-8')
    names = re.findall(r'^\| `(\w+)` \|', readme, re.M)
    require(len(names) == len(set(names)) == 29, 'expected 29 distinct README theorems')
    for name in names:
        require(f'ZarankiewiczK22.{name}' in theorems[MAIN] and
                f'Statements.{name}' in theorems[STATEMENTS], f'unchecked README theorem {name}')

    # Reconcile the two full V3 ranges independently of the axiom contract.
    cases = {name for name in theorems[CHECKS] if name.startswith('Checks.')}
    primes = (2, 3, 5, 7)
    squares = {f'Checks.exact_square_{p}_{d}' for p in primes for d in range(5)}
    mixed = {f'Checks.exact_mixed_{p}_{m}' for p in primes for m in range(p*p, p*p+p+1)}
    require(squares | mixed <= cases, f'missing V3 checks {sorted((squares | mixed) - cases)}')
    exact = sum(name.startswith('Checks.exact_') for name in cases)
    comparisons = sum(name.startswith('Checks.compare_') for name in cases)
    require((len(cases), exact, comparisons) == (57, 50, 5) and
            {'Checks.witness_24', 'Checks.upper_17'} <= cases, 'incomplete regression suite')
    print(f'{len(names)} README signatures, {len(cases)} regression checks including '
          f'{exact} exact applications and {comparisons} comparisons', flush=True)


def smoke(tests, sources, temp):
    """Every standalone companion needs an exact, nonempty output contract."""
    require(isinstance(tests, list), 'smoke must be an array')
    programs = {}
    for index, test in enumerate(tests):
        require(test.keys() == {'source', 'args', 'stdout_sha256', 'stderr_sha256'},
                f'bad smoke entry {index}')
        src, args = test['source'], test['args']
        require(src in sources and isinstance(args, list) and all(isinstance(x, str) for x in args),
                f'bad invocation {index}')
        if src not in programs:
            if src.endswith('.py'):
                programs[src] = [sys.executable, '-I', '-B', str(Path(src).resolve())]
            else:
                binary = temp / f'companion{index}'
                quiet(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-Werror',
                       str(Path(src).resolve()), '-o', str(binary)], timeout=240)
                programs[src] = [str(binary)]
        run = subprocess.run([*programs[src], *args], cwd=temp, capture_output=True,
                             timeout=300, stdin=subprocess.DEVNULL)
        require(run.returncode == 0 and run.stdout.strip(), f'{src} failed or empty output')
        for stream in ('stdout', 'stderr'):
            data = getattr(run, stream)
            require(hashlib.sha256(data).hexdigest() == test[stream + '_sha256'],
                    f'{src} unexpected {stream} {data[:1000]!r}')
    require(set(programs) == sources, f'untested companions {sources - set(programs)}')
    print(f'{len(programs)} standalone companions, {len(tests)} invocations', flush=True)


def main():
    require(len(sys.argv) == 1 and sys.flags.isolated and sys.flags.dont_write_bytecode
            and not sys.flags.optimize, 'usage: python3 -I -B ci/verify.py')
    files, manifest = integrity()
    require(Path('lean-toolchain').read_bytes() == (PIN + '\n').encode(), 'wrong Lean pin')
    contract = json.loads(Path(CONTRACT).read_bytes(), object_pairs_hook=unique)
    require(contract.keys() == {'proofs', 'definitions', 'spec_sha256', 'smoke'},
            'invalid contract keys')
    require(contract['spec_sha256'].keys() == {STATEMENTS, CHECKS}, 'missing specification locks')
    modules = {f for f in files if f.endswith('.lean')}
    require(modules == IMPORTS.keys() == contract['proofs'].keys() == contract['definitions'].keys(),
            'contract and build must cover every Lean source')
    sources = {f for f in files if f.endswith(('.py', '.cpp', '.cc', '.cxx', '.C'))} - {'ci/verify.py'}
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        coverage(compile_proofs(contract, temp))
        smoke(contract['smoke'], sources, temp)
    require(integrity() == (files, manifest), 'checkout or manifest changed during verification')


if __name__ == '__main__':
    main()
