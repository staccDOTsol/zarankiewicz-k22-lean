# Exact Zarankiewicz numbers one size below a projective plane

**For every prime `p`, with `n = p² + p`, the exact value is `z(n, n; 2, 2) = (p + 1)n − p`.** The upper bound holds for every natural order `q` with `n = q² + q`. The matching construction uses the repository's `IsPrimeNat` hypothesis.

**Strict improvement at `n = 12`.** Lean verified both the existence of a 45-one matrix and the universal ceiling of 45. The previous row and column KST inequalities both allow 46, since `46 · 34 = 1564 ≤ 1584 = 12² · 11`. The previous exact family has odd side lengths `p² + p + 1`. Every positive side length in the new family is even. The advance is relative to the local baseline `aed75fcaa0edd1a987f39b1e3a1e7a372a81d3f5`.

## Verified statements

The following declarations are in the `ZarankiewiczK22` namespace in [Section 6](ZarankiewiczK22.lean#L1138).

```lean
theorem truncated_projective_upper_bound (q : Nat)
    (M : Fin (q * q + q) -> Fin (q * q + q) -> Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * (q * q + q) - q

theorem zarankiewicz_k22_prime_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p) - p) ∧
    (∀ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p) - p)
```

## Proof

- Let `E` be the sum of `max(0, d − (q + 1))` over row degrees `d`. Let `F` be the column analogue. Suppose the matrix has at least `(q + 1)n − q + 1` ones.
- For a set of at most `q` rows, write `b` for its contribution to a column of degree `d`. Apply `(2a + 1)x ≤ x² + a(a + 1)` at `a = q + 1` and `x = d + b`. Bound the three sums of `d²`, `b²` and `bd` by counting pairs of rows. This gives fewer than `q` excess ones on every such set. Taking up to `q` rows of degree at least `q + 2` gives `E < q`. Transposing gives `F < q`.
- Count intersections again for all rows of degree at least `q + 1`. Adding `excess_balance` for the matrix and its transpose cancels the terms `qE` and `qF`. The assumed number of ones then gives `E + F ≥ 2(q + 1)`, a contradiction.
- For prime `p`, `pg2Trunc p` deletes the line at infinity and the point at infinity shared by the vertical lines. The restriction preserves rectangle-freeness. Of the `p² + p` remaining rows, exactly `p` lose one incidence each.

## V1 verification record (historical)

- `Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
- Source SHA-256 `3110bfa2e865f25cc05f5e1887c1adfbfd48b905bced78990faa7d003583c26d`
- `lean -DautoImplicit=false ZarankiewiczK22.lean` exited 0 with no diagnostics. The source has zero imports, proof holes, native decision tactics or added axioms.
- A second check used `-DwarningAsError=true` and exited 0. All 53 theorem declarations were audited. Each used only a subset of the three standard axioms. All 12 README headlines and all five new public theorems used exactly `[propext, Classical.choice, Quot.sound]`.
- `git diff --check` and `shasum -a 256 -c SHA256SUMS.txt` passed. All work stayed local.

### Lean output for every new theorem

```text
'ZarankiewiczK22.degOn_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.sumList_map_scale' depends on axioms: [propext]
'_private._stdin.0.ZarankiewiczK22.degOn_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.degOn_le' does not depend on any axioms
'_private._stdin.0.ZarankiewiczK22.discrete_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.small_set_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.filter_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.excess_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.count_high_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.column_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.ZarankiewiczK22.excess_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.truncated_projective_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.pg2Trunc_isK22Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.pg2Trunc_ones_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZarankiewiczK22.zarankiewicz_k22_prime_truncated_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reproduce against the current source

The V1 checks instantiate the one-deletion theorem at side 12 and test the KST inequality at 46 ones. The [Lean checks](ci/Checks.lean) run with the complete [declaration audit](ci/verify.py) from the repository root.

```sh
python3 -I -B ci/verify.py
```

## Full local diff

The patch covers the Lean source, README and checksum manifest relative to `aed75fcaa0edd1a987f39b1e3a1e7a372a81d3f5`. This report is excluded to avoid a recursive diff.

```text
 README.md            |  10 +-
 SHA256SUMS.txt       |   4 +-
 ZarankiewiczK22.lean | 320 ++++++++++++++++++++++++++++++++++++++++++++++++++-
 3 files changed, 323 insertions(+), 11 deletions(-)
```

````diff
diff --git a/README.md b/README.md
index 2a6d72f2927ed42c7e6fdd523567866b80b3f694..83866e4b50d5057ad0d3a61bf347261bc0535e1f 100644
--- a/README.md
+++ b/README.md
@@ -4,9 +4,9 @@ Support independent formalization work (one-time or monthly): https://github.com

 **Author:** Jarett Dunn (@staccoverflow)

-A completely self-contained, zero-import Lean 4 (`v4.37.1`, `-DautoImplicit=false`) formalization of the Kővári-Sós-Turán (KST) quadratic upper bound for `K_{2,2}`-free `0-1` matrices, the Reiman projective-plane upper bound for all `q : Nat`, and the infinite exact prime family via explicit construction of `PG(2, p)`.
+A self-contained, zero-import Lean 4 (`v4.37.1`, `-DautoImplicit=false`) formalization of the Kővári-Sós-Turán (KST) quadratic bounds and two exact prime families. The witnesses are the incidence matrix of `PG(2, p)` and its restriction after deleting an incident line and point.

-## Verified Theorems (`0` errors, `0` warnings, `0` `sorry`, `10/10` std-3 axioms)
+## Verified Theorems (`0` errors, `0` warnings, `12/12` with the three standard axioms)

 | Theorem | Statement |
 | --- | --- |
@@ -20,10 +20,12 @@ A completely self-contained, zero-import Lean 4 (`v4.37.1`, `-DautoImplicit=fals
 | `pg2_ones_eq` | Total ones of `PG(2, p)` equals `(p + 1) * (p^2 + p + 1)` |
 | `zarankiewicz_k22_prime_exact` | Exact equality `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)` for ALL primes `p : Nat` |
 | `pg2_kst_tight` | `e * (e - n) = n * (n * (n - 1))` on `PG(2, p)` (exact KST equality) |
+| `truncated_projective_upper_bound` | For every natural `q` and `n = q^2 + q`, any `K_{2,2}`-free `n x n` matrix has at most `(q + 1)n - q` ones |
+| `zarankiewicz_k22_prime_truncated_exact` | For every prime `p`, `z(p^2 + p, p^2 + p; 2, 2) = (p + 1)(p^2 + p) - p` |

 ## Scope Note

-This establishes exact values for the infinite prime projective-plane family `n = p^2 + p + 1` alongside the universal KST/Reiman upper bounds for all `(m, n)` and all `q : Nat`. Determining exact `z(n, n; 2, 2)` for general non-prime-power `n` remains open. Prime-power extensions `q = p^k` (`k >= 2`) via finite fields `GF(p^k)` are natural follow-ups.
+At `n = 12`, both KST inequalities allow 46 ones. The truncated bound gives 45, attained by `pg2Trunc 3`. Both projective upper bounds hold for all natural `q`. The constructions prove sharpness for prime orders. Extending them to `q = p^k` for `k >= 2` would require further work.

 ## Verification

@@ -31,4 +33,4 @@ This establishes exact values for the infinite prime projective-plane family `n
 lean -DautoImplicit=false ZarankiewiczK22.lean
 ```

-All 10 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
+All 12 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
diff --git a/SHA256SUMS.txt b/SHA256SUMS.txt
index 854a0e06c7501397dfd0a2c2264f993996dca525..a6e193b36dca078ab805720dd04001297411a94e 100644
--- a/SHA256SUMS.txt
+++ b/SHA256SUMS.txt
@@ -1,5 +1,5 @@
-137ca4266d7ed39ff2b5fb55515902184214a284b0c88758049708fa6b324d6e  ZarankiewiczK22.lean
-427fa85f10bfd865af8308ff492cd7d07b884b82519f0363e93a15cd736b85f7  README.md
+3110bfa2e865f25cc05f5e1887c1adfbfd48b905bced78990faa7d003583c26d  ZarankiewiczK22.lean
+d3323081a6dffe1ab1f12a9c3a52be777af7a39a1be401c5aea13afdf1114616  README.md
 1923c6801c27fd989b35dff6a3b2108b97b4e36f39d5933ce192617dca38752e  CHANGELOG.md
 d9456ea200594b8599dc726f8c7aeaab3e4216c35bb96763a5e2bc5e1b790a46  LICENSE
 2a04eb26d27c8fbfd311fc954638119205e07b6e3bb486a55cfce38dce4bfe51  .github/FUNDING.yml
diff --git a/ZarankiewiczK22.lean b/ZarankiewiczK22.lean
index 5eb8a96d495ac459c118183d5be7e03dde2abcd8..69f2f33db84f16fa781552562614d2aa8e61b248 100644
--- a/ZarankiewiczK22.lean
+++ b/ZarankiewiczK22.lean
@@ -1,13 +1,13 @@
 /-
 Zarankiewicz Problem z(m, n; 2, 2): Exact K22-Free 0-1 Matrix Bounds
-and Infinite Prime Projective-Plane Tightness Family in Zero-Import Lean 4.
+and Two Exact Prime Families in Zero-Import Lean 4.

 Authors: Jarett Dunn (@staccoverflow)
 Support independent formalization work (one-time or monthly):
 https://github.com/sponsors/staccDOTsol

-This file is completely self-contained (zero imports, zero sorry, zero admit,
-zero native_decide, zero bv_decide, strict `-DautoImplicit=false`).
+This file is self-contained. All proofs are kernel-checked with zero imports
+and strict `-DautoImplicit=false`.

 Main theorems:
 1. `nat_cauchy_schwarz`:
@@ -21,12 +21,15 @@ Main theorems:
 4. `reiman_projective_upper_bound`:
      For ALL `q : Nat`, any `K_{2,2}`-free `(q^2 + q + 1) x (q^2 + q + 1)` Boolean matrix
      has at most `(q + 1) * (q^2 + q + 1)` ones.
-5. `pg2_prime_is_k22_free` and `pg2_prime_ones_eq`:
+5. `pg2_prime_is_k22_free` and `pg2_ones_eq`:
      For ALL primes `p : Nat`, the explicit projective plane `PG(2, p)` incidence matrix
      of size `(p^2 + p + 1) x (p^2 + p + 1)` is `K_{2,2}`-free and has EXACTLY
      `(p + 1) * (p^2 + p + 1)` ones.
 6. `zarankiewicz_k22_prime_exact`:
      For ALL primes `p : Nat`, `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)`.
+7. `truncated_projective_upper_bound` and `zarankiewicz_k22_prime_truncated_exact`:
+     For n = q^2 + q, the maximum is at most (q + 1) * n - q for every natural q.
+     For prime q the truncated incidence matrix attains that bound.
 -/

 namespace ZarankiewiczK22
@@ -1120,6 +1123,313 @@ theorem pg2_kst_tight (p : Nat) (hp : 0 < p) :
     _ = n * (n * (p * p + p)) := by
         simp only [Nat.mul_left_comm, Nat.mul_comm]

-/-! ## Section 6: Axiom Audit Helper (commented out for clean library) -/
+/-! ## Section 6: One size below the projective plane
+
+Write n = q(q+1). A matrix with more than (q+1)n - q ones would have
+row and column excesses each less than q (`excess_lt`). Adding
+`excess_balance` for both orientations forces their sum to be
+at least 2(q+1). For prime q we reach the bound by deleting an incident
+line and point from the projective plane.
+-/
+
+/-- Number of ones in column `j` among rows in `S`. -/
+def degOn {m n : Nat} (M : Fin m -> Fin n -> Bool) (S : List (Fin m)) (j : Fin n) : Nat :=
+  countBool (fun i => M i j) S
+
+/-- Count pairs of rows sharing a column. Off the diagonal each pair contributes at most one. -/
+theorem degOn_pair_bound {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M)
+    (S T : List (Fin m)) (ht : T.Nodup) (hsub : ∀ i ∈ S, i ∈ T) :
+    sumList ((finList n).map (fun j => degOn M S j * degOn M T j)) + S.length ≤
+      S.length * T.length + sumList (S.map (rowDeg M)) := by
+  have hcons (i : Fin m) (U : List (Fin m)) (j : Fin n) :
+      degOn M (i :: U) j = (if M i j then 1 else 0) + degOn M U j := rfl
+  have hpair (i k : Fin m) (hne : i ≠ k) :
+      sumList ((finList n).map (fun j =>
+        (if M i j then 1 else 0) * (if M k j then 1 else 0))) ≤ 1 := by
+    have heq (j : Fin n) : (if M i j then 1 else 0) * (if M k j then 1 else 0) =
+        if M i j && M k j then 1 else 0 := by
+      cases M i j <;> cases M k j <;> rfl
+    simp only [heq]
+    apply countBool_le_one_of_unique (fun j => M i j && M k j) _ (List.nodup_finRange n)
+    intro j l _ _ hj hl
+    obtain ⟨hij, hkj⟩ := (Bool.and_eq_true _ _).mp hj
+    obtain ⟨hil, hkl⟩ := (Bool.and_eq_true _ _).mp hl
+    by_cases hjl : j = l
+    · exact hjl
+    · exact False.elim (Bool.noConfusion ((h i k j l hne hjl hij hil hkj).symm.trans hkl))
+  have hrow (i : Fin m) (U : List (Fin m)) (hu : U.Nodup) :
+      sumList ((finList n).map (fun j => (if M i j then 1 else 0) * degOn M U j)) +
+        (if i ∈ U then 1 else 0) ≤ U.length + (if i ∈ U then rowDeg M i else 0) := by
+    induction U with
+    | nil => simp [degOn, countBool, sumList, sumList_map_const]
+    | cons k U ih =>
+      obtain ⟨hk, hd⟩ := List.nodup_cons.mp hu
+      specialize ih hd
+      simp only [hcons, Nat.mul_add, sumList_map_add, List.length_cons, List.mem_cons]
+      by_cases he : i = k
+      · subst k
+        have heq (j : Fin n) : (if M i j then 1 else 0) * (if M i j then 1 else 0) =
+            (if M i j then 1 else 0) := by cases M i j <;> rfl
+        simp only [hk, heq, true_or, ↓reduceIte, Nat.add_zero, rowDeg, countBool] at ih ⊢
+        omega
+      · simp only [he, false_or]
+        have := hpair i k he
+        omega
+  induction S with
+  | nil => simp [degOn, countBool, sumList, sumList_map_const]
+  | cons i S ih =>
+    have hi := hsub i (by simp)
+    have hr := hrow i T ht
+    simp only [hi, ↓reduceIte] at hr
+    specialize ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk))
+    simp only [hcons, Nat.add_mul, sumList_map_add, List.length_cons, Nat.succ_mul,
+      List.map_cons, sumList]
+    omega
+
+private theorem sumList_map_scale {α : Type} (a : Nat) (f : α -> Nat) (xs : List α) :
+    sumList (xs.map (fun x => a * f x)) = a * sumList (xs.map f) := by
+  induction xs with
+  | nil => simp [sumList]
+  | cons x xs ih => simp only [List.map_cons, sumList, ih, Nat.mul_add]
+
+private theorem degOn_sum {m n : Nat} (M : Fin m -> Fin n -> Bool) (S : List (Fin m)) :
+    sumList ((finList n).map (degOn M S)) = sumList (S.map (rowDeg M)) := by
+  induction S with
+  | nil =>
+    change sumList ((finList n).map (fun _ => 0)) = 0
+    rw [sumList_map_const, Nat.mul_zero]
+  | cons i S ih =>
+    change sumList ((finList n).map (fun j => (if M i j then 1 else 0) + degOn M S j)) =
+      rowDeg M i + sumList (S.map (rowDeg M))
+    rw [sumList_map_add, ih]
+    rfl
+
+private theorem degOn_le {m n : Nat} (M : Fin m -> Fin n -> Bool) (j : Fin n)
+    {S T : List (Fin m)} (hs : S.Sublist T) : degOn M S j ≤ degOn M T j := by
+  induction hs with
+  | slnil => exact Nat.le_refl _
+  | cons i _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
+  | cons_cons i _ ih => exact Nat.add_le_add_left ih _
+
+/-- Sum of the amounts by which individual row degrees exceed the target q + 1. -/
+def rowExcess {m n : Nat} (M : Fin m -> Fin n -> Bool) (q : Nat) : Nat :=
+  sumList ((finList m).map (fun i => rowDeg M i - (q + 1)))
+
+/-- Discrete convexity between consecutive integers a and a + 1. -/
+private theorem discrete_square (a x : Nat) : (2 * a + 1) * x ≤ x * x + a * (a + 1) := by
+  rcases Nat.le_total x a with hx | hx
+  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
+    have : x * x + (x + d) * (x + d + 1) = (2 * (x + d) + 1) * x + d * d + d := by grind
+    omega
+  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
+    have : (a + d) * (a + d) + a * (a + 1) + d = (2 * a + 1) * (a + d) + d * d := by grind
+    have := Nat.le_mul_self d
+    omega
+
+/-- Suppose the matrix exceeds the proposed bound. Every set of at most q rows
+    has fewer than q extra ones above its combined target. For column j, let
+    d j count all its ones and b j count those in S. Apply discrete convexity to
+    d j + b j, bounding the three terms of its square by row pair counts. -/
+private theorem small_set_bound {q n : Nat} (hn : n = q * q + q)
+    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) (he : (q + 1) * n < totalOnes M + q)
+    (S : List (Fin n)) (hs : S.Nodup) (hk : S.length ≤ q) :
+    sumList (S.map (rowDeg M)) < (q + 1) * S.length + q := by
+  let T := finList n
+  let d := degOn M T
+  let b := degOn M S
+  have ht : T.Nodup := List.nodup_finRange n
+  -- Bound the sums of d², b² and b·d, respectively.
+  have hA := degOn_pair_bound M h T T ht (fun _ hi => hi)
+  have hB := degOn_pair_bound M h S S hs (fun _ hi => hi)
+  have hC := degOn_pair_bound M h S T ht (fun i _ => mem_finList i)
+  have hsq (j : Fin n) : (2 * (q + 1) + 1) * (d j + b j) ≤
+      d j * d j + b j * b j + 2 * (b j * d j) + (q + 1) * (q + 2) := by
+    have hx := discrete_square (q + 1) (d j + b j)
+    rw [show (d j + b j) * (d j + b j) = d j * d j + b j * b j + 2 * (b j * d j) by grind] at hx
+    exact hx
+  have hu := sumList_map_le _ _ (finList n) (fun j _ => hsq j)
+  simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
+    d, b, T, degOn_sum] at hu
+  simp only [T, length_finList] at hA hC
+  change (q + 1) * n < sumList ((finList n).map (rowDeg M)) + q at he
+  apply Nat.lt_of_not_ge
+  intro hr
+  have he' := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt he)
+  have hr' := Nat.mul_le_mul_left q hr
+  have hk' := Nat.mul_self_le_mul_self hk
+  -- With n = q(q + 1), the terms in n² and in |S|·n cancel.
+  have h1 : n * n + n * ((q + 1) * (q + 2)) = 2 * ((q + 1) * ((q + 1) * n)) := by rw [hn]; grind
+  have h2 : S.length * n = q * ((q + 1) * S.length) := by grind
+  rw [Nat.succ_mul (2 * (q + 1)), Nat.mul_assoc 2, Nat.mul_add (q + 1),
+    Nat.succ_mul q (sumList (S.map (rowDeg M)))] at hu
+  rw [Nat.mul_succ, Nat.mul_add (q + 1) _ q, Nat.succ_mul q q] at he'
+  rw [Nat.mul_add] at hr'
+  omega
+
+/-- Both cutoffs q + 1 and q + 2 retain every positive contribution to the excess. -/
+private theorem filter_excess {α : Type} (f : α -> Nat) (xs : List α) {q t : Nat}
+    (hlo : q + 1 ≤ t) (hhi : t ≤ q + 2) :
+    let S := xs.filter (fun i => decide (t ≤ f i))
+    sumList (S.map f) = (q + 1) * S.length + sumList (xs.map (fun i => f i - (q + 1))) := by
+  induction xs with
+  | nil => simp [sumList]
+  | cons i xs ih =>
+    simp only [List.filter_cons, decide_eq_true_eq, List.map_cons, sumList]
+    split
+    · simp only [List.map_cons, sumList, List.length_cons, Nat.mul_succ]
+      omega
+    · omega
+
+/-- If more than q rows exceed the target, take q of them to contradict
+    the small set bound. Otherwise apply that bound to all of them at once. -/
+private theorem excess_lt {q n : Nat} (hn : n = q * q + q)
+    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) (he : (q + 1) * n < totalOnes M + q) :
+    rowExcess M q < q := by
+  let S := (finList n).filter (fun i => decide (q + 2 ≤ rowDeg M i))
+  have hs : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
+  have hk : S.length ≤ q := by
+    apply Nat.le_of_not_gt
+    intro hgt
+    have htake := small_set_bound hn M h he (S.take q)
+      ((List.take_sublist q S).nodup hs) (by rw [List.length_take]; omega)
+    have hlo := sumList_map_le (fun _ => q + 2) (rowDeg M) (S.take q) (fun i hi =>
+      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi : i ∈ S)).2)
+    rw [sumList_map_const, Nat.mul_comm, Nat.succ_mul (q + 1)] at hlo
+    rw [List.length_take_of_le (Nat.le_of_lt hgt)] at hlo htake
+    omega
+  have hg := small_set_bound hn M h he S hs hk
+  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
+    filter_excess (rowDeg M) (finList n) (Nat.le_succ (q + 1)) (Nat.le_refl _)
+  omega
+
+private theorem count_high_rows {α : Type} (f : α -> Nat) (xs : List α) (q : Nat) :
+    sumList (xs.map f) ≤ q * xs.length + (xs.filter (fun i => decide (q + 1 ≤ f i))).length +
+      sumList (xs.map (fun i => f i - (q + 1))) := by
+  induction xs with
+  | nil => simp [sumList]
+  | cons i xs ih =>
+    simp only [List.filter_cons, decide_eq_true_eq, List.map_cons, sumList,
+      List.length_cons, Nat.mul_succ]
+    split
+    · rw [List.length_cons]; omega
+    · omega
+
+/-- With b selected ones among d ones in a column, the selected ones can
+    use at most q times that column's shortfall below q + 1. -/
+private theorem column_charge (q d b : Nat) (h : b ≤ d) :
+    (q + 1) * b + q * d ≤ b * d + q * (q + 1) + q * (d - (q + 1)) := by
+  by_cases hd : d ≤ q
+  · have hx := Nat.mul_le_mul_right (q + 1 - d) (Nat.le_trans h hd)
+    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b (q + 1)] at hx
+    have := Nat.mul_le_mul_left q (show d ≤ q + 1 by omega)
+    omega
+  · have hx := Nat.mul_le_mul_right b (show q + 1 ≤ d by omega)
+    rw [Nat.mul_comm d b] at hx
+    rw [Nat.mul_sub]
+    omega
+
+/-- Select every row of degree at least q + 1. Their excess has to be
+    supported by the columns below target, since two rows meet at most once. -/
+private theorem excess_balance {q n : Nat} (hn : n = q * q + q)
+    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) :
+    (q + 1) * totalOnes M + n + q * rowExcess M q ≤
+      (q + 1) * ((q + 1) * n) + q * rowExcess (transpose M) q + rowExcess M q := by
+  let S := (finList n).filter (fun i => decide (q + 1 ≤ rowDeg M i))
+  have hs : S.Sublist (finList n) := List.filter_sublist
+  have hp := degOn_pair_bound M h S (finList n) (List.nodup_finRange n)
+    (fun i _ => mem_finList i)
+  rw [length_finList] at hp
+  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
+    filter_excess (rowDeg M) (finList n) (Nat.le_refl _) (Nat.le_succ _)
+  have hc : totalOnes M ≤ q * n + S.length + rowExcess M q := by
+    have := count_high_rows (rowDeg M) (finList n) q
+    rw [length_finList] at this
+    exact this
+  have hu := sumList_map_le _ _ (finList n) (fun j _ =>
+    column_charge q _ _ (degOn_le M j hs))
+  simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
+    degOn_sum] at hu
+  change (q + 1) * sumList (S.map (rowDeg M)) + q * totalOnes M ≤
+    _ + q * rowExcess (transpose M) q at hu
+  have h1 : n * (q * (q + 1)) + q * n + n = (q + 1) * ((q + 1) * n) := by grind
+  have h2 : S.length * n = q * ((q + 1) * S.length) := by grind
+  rw [Nat.succ_mul, hsum, Nat.mul_add q] at hu
+  rw [Nat.succ_mul q (totalOnes M)]
+  omega
+
+/-- Upper bound one size below the projective-plane order, attained for prime q. -/
+theorem truncated_projective_upper_bound (q : Nat)
+    (M : Fin (q * q + q) -> Fin (q * q + q) -> Bool) (h : IsK22Free M) :
+    totalOnes M ≤ (q + 1) * (q * q + q) - q := by
+  let n := q * q + q
+  have hn : n = q * q + q := rfl
+  suffices totalOnes M + q ≤ (q + 1) * n by exact Nat.le_sub_of_add_le this
+  apply Nat.le_of_not_gt
+  intro he
+  have ht := transpose_isK22Free M h
+  have het : (q + 1) * n < totalOnes (transpose M) + q := by
+    rw [totalOnes_transpose]
+    exact he
+  have hr := excess_lt hn M h he
+  have hc := excess_lt hn (transpose M) ht het
+  -- The mixed terms cancel when the two orientations are added.
+  have hrow := excess_balance hn M h
+  have hcol := excess_balance hn (transpose M) ht
+  rw [totalOnes_transpose, show transpose (transpose M) = M from rfl] at hcol
+  have hx := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt he)
+  rw [Nat.mul_succ, Nat.mul_add (q + 1) (totalOnes M), Nat.succ_mul q q] at hx
+  omega
+
+/-- Delete the line at infinity and its point incident with the vertical lines. -/
+def pg2Trunc (p : Nat) (l t : Fin (p * p + p)) : Bool :=
+  pg2Inc p l.castSucc t.castSucc
+
+theorem pg2Trunc_isK22Free (p : Nat) (hp : IsPrimeNat p) :
+    IsK22Free (pg2Trunc p) := by
+  intro i k j l hik hjl
+  exact pg2_prime_is_k22_free p hp i.castSucc k.castSucc j.castSucc l.castSucc
+    (fun h => hik (Fin.castSucc_inj.mp h))
+    (fun h => hjl (Fin.castSucc_inj.mp h))
+
+/-- Among the surviving lines, exactly the `p` vertical lines lose one incidence. -/
+theorem pg2Trunc_ones_eq (p : Nat) (hp : 0 < p) :
+    totalOnes (pg2Trunc p) = (p + 1) * (p * p + p) - p := by
+  let lost := fun l : Fin (p * p + p) => if p * p ≤ l.val then 1 else 0
+  have hrow (l : Fin (p * p + p)) : rowDeg (pg2Trunc p) l + lost l = p + 1 := by
+    have hlast : pg2Inc p l.castSucc (Fin.last (p * p + p)) =
+        !(decide (l.val < p * p)) := by
+      have hge : ¬ p * p + p < p * p := by omega
+      simp [pg2Inc, hge, l.isLt]
+    have h := pg2_row_deg_eq p hp l.castSucc
+    simp only [rowDeg, countBool, finList, List.finRange_succ_last, List.map_append,
+      List.map_map, List.map_singleton, sumList_append, sumList, Nat.add_zero, hlast] at h
+    by_cases hl : l.val < p * p <;> simpa [lost, hl, rowDeg, countBool, pg2Trunc, finList,
+      Function.comp_def, ← Nat.not_lt] using! h
+  have hlost : sumList ((finList (p * p + p)).map lost) = p := by
+    have hc := countBool_finList_eq_countRange (p * p + p) (fun t => !(decide (t < p * p)))
+    rw [countRange_add] at hc
+    have hzero : countRange (p * p) (fun t => !(decide (t < p * p))) = 0 := by
+      apply countBool_eq_zero_of_all_false
+      intro t ht
+      simp [List.mem_range.mp ht]
+    rw [hzero, Nat.zero_add] at hc
+    simp [countBool, Nat.not_lt, sumList_map_const, List.length_range,
+      lost] at hc ⊢
+    exact hc
+  have h := sumList_map_eq _ (fun _ => p + 1) (finList (p * p + p)) (fun i _ => hrow i)
+  rw [sumList_map_add, hlost, sumList_map_const, length_finList, Nat.mul_comm (p * p + p) (p + 1)] at h
+  rw [← h, Nat.add_sub_cancel]
+  rfl
+
+/-- Exact value one size below the projective plane for every prime p.
+    z(p²+p, p²+p; 2, 2) = (p + 1)(p²+p) - p. -/
+theorem zarankiewicz_k22_prime_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
+    (∃ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
+      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p) - p) ∧
+    (∀ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
+      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p) - p) := by
+  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
+  exact ⟨⟨pg2Trunc p, pg2Trunc_isK22Free p hp, pg2Trunc_ones_eq p hpos⟩,
+         truncated_projective_upper_bound p⟩

 end ZarankiewiczK22
````
