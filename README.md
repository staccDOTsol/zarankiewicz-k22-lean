Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Zarankiewicz Problem `z(m, n; 2, 2)` in Zero-Import Lean 4

**Author:** Jarett Dunn (@staccoverflow)

A completely self-contained, zero-import Lean 4 (`v4.37.1`, `-DautoImplicit=false`) formalization of the Kővári-Sós-Turán (KST) quadratic upper bound for `K_{2,2}`-free `0-1` matrices, the Reiman projective-plane upper bound for all `q : Nat`, and the infinite exact prime family via explicit construction of `PG(2, p)`.

## Verified Theorems (`0` errors, `0` warnings, `0` `sorry`, `10/10` std-3 axioms)

| Theorem | Statement |
| --- | --- |
| `nat_cauchy_schwarz` | `(xs.sum)^2 <= xs.length * (xs.map (fun x => x * x)).sum` for all `xs : List Nat` |
| `k22_free_double_count` | `sum_i d_i * (d_i - 1) <= n * (n - 1)` for every `K_{2,2}`-free `m x n` Boolean matrix |
| `kst_k22_upper_bound` | `e * (e - m) <= m * (n * (n - 1))` for all `m, n : Nat` and any `K_{2,2}`-free `m x n` matrix with `e` ones |
| `kst_k22_upper_bound_col` | `e * (e - n) <= n * (m * (m - 1))` (via transpose) |
| `reiman_projective_upper_bound` | `e <= (q + 1) * (q^2 + q + 1)` for ALL `q : Nat` and any `K_{2,2}`-free `(q^2 + q + 1) x (q^2 + q + 1)` matrix |
| `pg2_prime_is_k22_free` | Explicit `PG(2, p)` incidence matrix is `K_{2,2}`-free for ALL primes `p : Nat` |
| `pg2_row_deg_eq` | Every line of `PG(2, p)` contains exactly `p + 1` points |
| `pg2_ones_eq` | Total ones of `PG(2, p)` equals `(p + 1) * (p^2 + p + 1)` |
| `zarankiewicz_k22_prime_exact` | Exact equality `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)` for ALL primes `p : Nat` |
| `pg2_kst_tight` | `e * (e - n) = n * (n * (n - 1))` on `PG(2, p)` (exact KST equality) |

## Scope Note

This establishes exact values for the infinite prime projective-plane family `n = p^2 + p + 1` alongside the universal KST/Reiman upper bounds for all `(m, n)` and all `q : Nat`. Determining exact `z(n, n; 2, 2)` for general non-prime-power `n` remains open. Prime-power extensions `q = p^k` (`k >= 2`) via finite fields `GF(p^k)` are natural follow-ups.

## Verification

```sh
lean -DautoImplicit=false ZarankiewiczK22.lean
```

All 10 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
