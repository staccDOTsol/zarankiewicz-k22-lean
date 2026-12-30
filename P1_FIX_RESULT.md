# P1 verification backfill for zarankiewicz-k22-lean

**Local verification passed on 2026-12-30.** The gate checked 507 compiled theorems and 23 definitions across three modules, including all 57 regression checks. Work stayed local.

## Scope of the audit

The P1 row in `AUDIT_AND_PLAN.md` uses the checkout name `zarankiewicz_k22_lean`. Its seven-entry manifest covered the V2 main source, whose digest starts with `31cfa77d`. Six unlisted work files were present at audit time. The checkout at the start of this fix already contained the V3 source (digest `00ce0e08…`), all three proof records and none of those temporary files. The [V3 record](NEXT_STEP_RESULT_V3.md) documents their cleanup.

| Former work file | Current proof coverage in ZarankiewiczK22.lean |
| --- | --- |
| `.v3_spread.lean` | Row selection in section 9 |
| `.v3_rectangle.lean` | Near-square bound and mixed witnesses in sections 9 and 11 |
| `.v3_shortfall.lean` | `quad_shortfall` in section 12 |
| `.v3_excess.lean` | `quad_four_excess` and `quad_oriented` in section 12 |
| `.v3_triangle.lean` | Pencil and triangle witnesses in sections 13 and 14 |
| `.v3_upper.lean` | Three- and four-deletion bounds in sections 10 and 12 |

The table identifies related proof obligations by topic. The old fragments were unavailable for a byte-for-byte comparison. The gate compiles every present Lean source and rejects unlisted files, including hidden fragments. The main file retains its proofs and has corrected comments about hypotheses, case splits and bounds.

No standalone C++ or Python checker was present. There was no C++ translation unit to compile. The template's C++ path uses `-std=c++17 -O2 -Wall -Wextra -Werror`, and Python runs with `-I -B`. The empty companion list is checked against the actual source inventory. The report snippets now point to a single executable gate.

## What ran

From the checkout root, run

```sh
python3 -I -B ci/verify.py
```

The local toolchain was Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, on arm64 macOS. Fresh compilation used `-DautoImplicit=false -DwarningAsError=true` with zero diagnostics. The [contract](ci/contract.json) fixes each declaration's exact transitive dependencies, including private and generated names. All 23 definitions have empty axiom sets.

| Module | Theorems | All three standard axioms | Only propext | No axioms | Definitions |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Main proof](ZarankiewiczK22.lean) | 400 | 369 | 14 | 17 | 20 |
| [Statement checks](ci/Statements.lean) | 44 | 29 | 5 | 10 | 3 |
| [Regression checks](ci/Checks.lean) | 63 | 58 | 0 | 5 | 0 |

An independent `#print axioms` run agreed with the compiled inventory for all 106 authored theorems and 15 definitions in the zero-import main file. Of the 106, 93 used `propext`, `Classical.choice` and `Quot.sound`, nine used only `propext`, and four used none. The statement module checks all 29 README theorem types and the meanings of the 15 definitions.

The regression module has 57 public checks plus six private or generated helper theorems. Its 50 exact-value applications each require a witness and a universal upper bound. Some dimensions recur under different theorem applications.

| Record | Exact applications | Additional checks |
| --- | ---: | --- |
| V1 | 1 | KST at side 12 |
| V2 | 5 | KST and the discrete bound at side 11 |
| V3 | 44 | Both side-10 comparisons, a 120-one witness at side 24 and an upper bound of 74 at side 17 |

V3 covers `p ∈ {2,3,5,7}` with every `d = 0,…,4` and every mixed row count `p² ≤ m ≤ p²+p`, plus three direct applications. The side-24 and side-17 results remain one-sided. In `double_numeric`, the `q ≥ 10` proof uses the excess cutoff. For `2 ≤ q ≤ 9`, kernel `decide` checks the implication from the two inequalities over 612 triples with `0 ≤ E < 2q` and `0 ≤ k ≤ E`.

## Failure checks and limits

All 14 negative runs in temporary copies exited nonzero. They covered extra arguments, optimized Python, a stale checksum, a duplicate manifest entry, an unlisted hidden Lean file, a listed module missing from the build, an extra import, an option override, an extra theorem hypothesis, a changed axiom set, a missing private theorem entry, a missing comparison, a wrong exact value and a duplicated case. The changed hypothesis and the incorrect side-53 value both produced Lean type errors.

The [manifest](SHA256SUMS.txt) covers all 15 other files. Strict SHA-256 checks run before and after verification. The [workflow](.github/workflows/lean-and-companion-ci.yml) uses a self-hosted runner, read-only contents permission and checkout without persisted credentials. Local YAML and shell checks passed. The setup step selected Lean 4.37.1 from PATH without invoking apt-get. The installation fallback was not exercised.

The local base was `aed75fcaa0edd1a987f39b1e3a1e7a372a81d3f5` with pre-existing working-tree edits. The reviewed main source SHA-256 is `069b02aef0ab21dbfe5bec4bb366351bcef1943a961a535144b5e71623772c58`. There was no push, remote runner registration, fork-policy change or GitHub Actions run. Hosted status and annotation counts remain unverified.
