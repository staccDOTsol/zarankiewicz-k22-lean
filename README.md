Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Zarankiewicz Problem `z(m, n; 2, 2)` in Zero-Import Lean 4

**Author:** Jarett Dunn (@staccoverflow)

For every prime `p`, write `N = p² + p + 1`. **The exact square values cover every deletion count from 0 through 4.** Each value includes a rectangle-free Boolean matrix attaining the stated number of ones and a matching upper bound for every such matrix.

| Dimensions | Maximum number of ones |
| --- | --- |
| `(N−3) × (N−3)` | `(p+1)(N−3) − (3p−3)` |
| `(N−4) × (N−4)` | `(p+1)(N−4) − (4p−5)` |
| `(N−2) × (N−1)` | `(p+1)(N−2) − (p−1)` |

More generally, `z(m,N−1;2,2) = pm + p²` for `p² ≤ m ≤ p²+p`. For the full set of columns, `z(N−s,N;2,2) = (p+1)(N−s)` whenever `s(s−1) < 2p` and `0 ≤ s ≤ N`.

The zero-import Lean 4.37.1 source proves universal Kővári-Sós-Turán bounds and constructs witnesses from `PG(2,p)`. See the [V3 proof and verification record](NEXT_STEP_RESULT_V3.md), [V2](NEXT_STEP_RESULT_V2.md) and [V1](NEXT_STEP_RESULT.md).

## Selected theorems

All parameters are natural numbers. Subtraction stops at zero. The bounds assume a Boolean matrix with no all-one `2 × 2` submatrix on distinct rows and columns. Write `e` for the number of ones. For the prime-order results, `IsPrimeNat p` means `p ≥ 2` and `p ∣ ab` implies `p ∣ a` or `p ∣ b` for every pair of natural numbers.

| Theorem | Statement |
| --- | --- |
| `nat_cauchy_schwarz` | `(sumList xs)^2 ≤ xs.length * sumList (xs.map (fun x => x * x))` for every `xs : List Nat` |
| `k22_free_double_count` | `sum_i d_i * (d_i - 1) <= n * (n - 1)` for every `K_{2,2}`-free `m x n` Boolean matrix |
| `kst_k22_upper_bound` | `e * (e - m) <= m * (n * (n - 1))` for all `m, n : Nat` and any `K_{2,2}`-free `m x n` matrix with `e` ones |
| `kst_k22_upper_bound_col` | `e * (e - n) <= n * (m * (m - 1))` (via transpose) |
| `reiman_projective_upper_bound` | `e <= (q + 1) * (q^2 + q + 1)` for ALL `q : Nat` and any `K_{2,2}`-free `(q^2 + q + 1) x (q^2 + q + 1)` matrix |
| `pg2_prime_is_k22_free` | Explicit `PG(2, p)` incidence matrix is `K_{2,2}`-free for ALL primes `p : Nat` |
| `pg2_row_deg_eq` | For `p > 0`, every row of `pg2Inc p` has exactly `p + 1` ones |
| `pg2_ones_eq` | For `p > 0`, the total for `pg2Inc p` is `(p + 1) * (p^2 + p + 1)` |
| `zarankiewicz_k22_prime_exact` | Exact equality `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)` for ALL primes `p : Nat` |
| `pg2_kst_tight` | For `p > 0` and `n = p²+p+1`, `e * (e - n) = n * (n * (n - 1))` on `pg2Inc p` |
| `truncated_projective_upper_bound` | For every natural `q` and `n = q^2 + q`, any `K_{2,2}`-free `n x n` matrix has at most `(q + 1)n - q` ones |
| `zarankiewicz_k22_prime_truncated_exact` | For every prime `p`, `z(p^2 + p, p^2 + p; 2, 2) = (p + 1)(p^2 + p) - p` |
| `k22_discrete_column_bound` | For every natural `q`, `2qe + m ≤ m² + nq(q+1)` |
| `asymmetric_projective_bound` | For `m+s = q²+q+1 = n`, `2qe ≤ 2q(q+1)m + s(s−1)` |
| `asymmetric_projective_upper_bound` | If also `s(s−1) < 2q`, then `e ≤ (q+1)m` |
| `zarankiewicz_k22_prime_line_deletions_exact` | For prime `p` and `m+s = N` with `s(s−1) < 2p`, `z(m, N; 2, 2) = (p+1)m` |
| `zarankiewicz_k22_prime_asymmetric_exact` | In particular, `z(N−1, N; 2, 2) = (p+1)(N−1)` |
| `double_truncated_projective_upper_bound` | For all `q ≥ 2` and `n = q²+q−1`, `e ≤ (q+1)n − (2q−1)` on a square of side `n` |
| `pg2DoubleTrunc_witness` | Two line and two point deletions attain that bound at prime orders |
| `zarankiewicz_k22_prime_double_truncated_exact` | For prime `p`, `z(N−2, N−2; 2, 2) = (p+1)(N−2) − (2p−1)` |
| `k22_near_square_bound` | For `n=q²+t`, `q²+t²+t≤2qt+q+2b`, `b(b+1)<2t` and `m≥qt+b`, the maximum is at most `qm+qt+b` |
| `zarankiewicz_k22_prime_mixed_family_exact` | Exact values with `N−1` columns and every row count from `p²` to `N−1` |
| `zarankiewicz_k22_prime_mixed_truncated_exact` | Exact value for `(N−2) × (N−1)` |
| `triple_truncated_projective_upper_bound` | Universal three-deletion bound for every `q≥2` |
| `zarankiewicz_k22_prime_triple_truncated_exact` | Exact square value at `N−3` |
| `quadruple_truncated_projective_upper_bound` | Universal four-deletion bound for every `q≥2` |
| `zarankiewicz_k22_prime_quadruple_truncated_exact` | Exact square value at `N−4` |
| `zarankiewicz_k22_prime_small_deletions_exact` | One formula for all five squares `N−d` with `0≤d≤4` |
| `pg2PencilTrunc_witness` | For prime `p` and `2≤d≤p+2`, deleting `d` lines and `d` points with `3d−3` common incidences gives a lower bound |

## Scope Note

At side 10, both KST and the discrete bound at 3 allow 35 ones. The exact maximum is 34. The upper bounds apply without primality. The matching constructions here use prime orders. General prime powers remain outside these constructions. The pencil construction alone gives no optimality claim for `d > 4`.

In the two-deletion proof, `double_numeric` first handles `q ≥ 10` algebraically from `E < 2q`. For `2 ≤ q ≤ 9`, Lean's kernel checks the implication from the two pair-count inequalities to the same strict estimate using `decide`, with `0 ≤ E < 2q` and `0 ≤ k ≤ E`. The [V2 proof](NEXT_STEP_RESULT_V2.md#square-proof) gives the inequalities. Both branches are exact.

## Verification

From the repository root with Lean 4.37.1, Python 3 and `sha256sum` on `PATH`, run

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) verifies the complete manifest before and after a fresh build with `-DautoImplicit=false -DwarningAsError=true`. Only the main proof has zero explicit imports. Its 106 authored theorems and 15 definitions expand to 400 theorems and 20 definitions including compiler-generated declarations.

- [Statements](ci/Statements.lean) checks the 29 signatures above and the meanings of all 15 definitions.
- [Checks](ci/Checks.lean) replays all 57 checks from the three records. These cover 50 exact-value applications, five numerical comparisons, a side-24 witness and a side-17 upper bound.
- The [contract](ci/contract.json) locks every compiled theorem and definition in all three modules to its exact transitive axiom set, including empty sets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Changes to the two check modules require review of their contract digests.

There are no standalone C++ or Python companions. The [self-hosted workflow](.github/workflows/lean-and-companion-ci.yml) uses the same command. See the [local verification record](P1_FIX_RESULT.md) for results and limits.
