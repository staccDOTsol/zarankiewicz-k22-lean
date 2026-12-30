/-
Zarankiewicz Problem z(m, n; 2, 2): Exact K22-Free 0-1 Matrix Bounds
and Exact Prime Families in Zero-Import Lean 4.

Authors: Jarett Dunn (@staccoverflow)
Support independent formalization work (one-time or monthly):
https://github.com/sponsors/staccDOTsol

This file is self-contained. All proofs are kernel-checked with zero imports
and strict `-DautoImplicit=false`.

Main theorems:
1. `nat_cauchy_schwarz`:
     For any list of natural numbers `xs`, `(sumList xs)^2 <= xs.length * sumList (xs.map (fun x => x*x))`.
2. `k22_free_double_count`:
     For any `m n : Nat` and any `K_{2,2}`-free `m x n` Boolean matrix `M`,
     `∑_{i < m} d_i * (d_i - 1) <= n * (n - 1)`, where `d_i` is the number of `1`s in row `i`.
3. `kst_k22_upper_bound` and `kst_k22_upper_bound_col`:
     For any `m n : Nat` and any `K_{2,2}`-free `m x n` Boolean matrix `M` with `e` ones,
     `e * (e - m) <= m * n * (n - 1)` and `e * (e - n) <= n * m * (m - 1)`.
4. `reiman_projective_upper_bound`:
     For ALL `q : Nat`, any `K_{2,2}`-free `(q^2 + q + 1) x (q^2 + q + 1)` Boolean matrix
     has at most `(q + 1) * (q^2 + q + 1)` ones.
5. `pg2_prime_is_k22_free` and `pg2_ones_eq`:
     For ALL primes `p : Nat`, the explicit projective plane `PG(2, p)` incidence matrix
     of size `(p^2 + p + 1) x (p^2 + p + 1)` is `K_{2,2}`-free and has EXACTLY
     `(p + 1) * (p^2 + p + 1)` ones.
6. `zarankiewicz_k22_prime_exact`:
     For ALL primes `p : Nat`, `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)`.
7. `truncated_projective_upper_bound` and `zarankiewicz_k22_prime_truncated_exact`:
     For n = q^2 + q, the maximum is at most (q + 1) * n - q for every natural q.
     For prime q the truncated incidence matrix attains that bound.
8. `zarankiewicz_k22_prime_line_deletions_exact` and `zarankiewicz_k22_prime_asymmetric_exact`:
     For prime p, N = p^2 + p + 1, 0 ≤ s ≤ N and s(s - 1) < 2p, keeping N - s lines and all N points is optimal.
9. `double_truncated_projective_upper_bound` and `zarankiewicz_k22_prime_double_truncated_exact`:
     For n = q^2 + q - 1 and q ≥ 2, the maximum is at most (q + 1) * n - (2q - 1).
     For prime q, deleting two lines and two points with three incidences attains it.
10. `zarankiewicz_k22_prime_small_deletions_exact`:
     For prime p, d from 0 through 4 and n = p^2 + p + 1 - d, the maximum is
     (p+1)n - (d(p+1) - max(d,3d-3)). The last two cases use Sections 10 and 12.
11. `zarankiewicz_k22_prime_mixed_family_exact`:
     For prime p and p^2 ≤ m ≤ p^2+p, z(m,p^2+p;2,2) = pm + p^2.
12. `pg2PencilTrunc_witness`:
     For prime p and 2 ≤ d ≤ p+2, deleting d lines and d points with 3d-3 common incidences gives a lower bound.
-/

namespace ZarankiewiczK22

/-! ## Section 1: Basic List Summing and Discrete Cauchy-Schwarz -/

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_nil : sumList [] = 0 := rfl

theorem sumList_cons (x : Nat) (xs : List Nat) :
    sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_map_const {α : Type} (c : Nat) (xs : List α) :
    sumList (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.succ_mul]
    exact Nat.add_comm c (xs.length * c)

theorem sumList_map_add {α : Type} (f g : α -> Nat) (xs : List α) :
    sumList (xs.map (fun a => f a + g a)) = sumList (xs.map f) + sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih]
    omega

theorem sumList_map_le {α : Type} (f g : α -> Nat) (xs : List α)
    (h : ∀ a, a ∈ xs -> f a <= g a) :
    sumList (xs.map f) <= sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx : f x <= g x := h x (by simp)
    have hxs : sumList (xs.map f) <= sumList (xs.map g) :=
      ih (fun a ha => h a (by simp [ha]))
    simp [sumList]
    omega

theorem sumList_map_eq {α : Type} (f g : α -> Nat) (xs : List α)
    (h : ∀ a, a ∈ xs -> f a = g a) :
    sumList (xs.map f) = sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx : f x = g x := h x (by simp)
    have hxs : sumList (xs.map f) = sumList (xs.map g) :=
      ih (fun a ha => h a (by simp [ha]))
    simp [sumList, hx, hxs]

/-- Pointwise quadratic inequality: `2 * x * s <= n * x^2 + sumsq` summed gives Cauchy-Schwarz. -/
theorem sum_sq_cross_bound (x : Nat) (xs : List Nat) :
    2 * x * sumList xs <= xs.length * (x * x) + sumList (xs.map (fun y => y * y)) := by
  induction xs with
  | nil => simp [sumList]
  | cons y ys ih =>
    have h2 : 2 * x * y <= x * x + y * y := by
      have hsq : ∀ a b : Nat, b <= a -> 2 * a * b <= a * a + b * b := by
        intro a b hle
        let d := a - b
        have ha : a = b + d := by omega
        rw [ha]
        have hl : 2 * (b + d) * b = 2 * b * b + 2 * d * b := by
          rw [Nat.mul_add, Nat.add_mul]
        have hr : (b + d) * (b + d) + b * b = 2 * b * b + 2 * d * b + d * d := by
          have h1 := Nat.add_mul b d (b + d)
          have h2 := Nat.mul_add b b d
          have h3 := Nat.mul_add d b d
          have h4 : b * d = d * b := Nat.mul_comm b d
          have h5 : 2 * b * b = b * b + b * b := by rw [Nat.two_mul, Nat.add_mul]
          have h6 : 2 * d * b = d * b + d * b := by rw [Nat.two_mul, Nat.add_mul]
          omega
        omega
      by_cases hle : y <= x
      · exact hsq x y hle
      · have hcomm : 2 * x * y = 2 * y * x := by
          simp only [Nat.mul_assoc, Nat.mul_comm x y]
        rw [hcomm, Nat.add_comm (x * x) (y * y)]
        exact hsq y x (by omega)
    have hmul : 2 * x * (y + sumList ys) = 2 * x * y + 2 * x * sumList ys :=
      Nat.mul_add (2 * x) y (sumList ys)
    have hrhs_eq : (ys.length + 1) * (x * x) + (y * y + sumList (ys.map (fun y => y * y))) =
        x * x + y * y + (ys.length * (x * x) + sumList (ys.map (fun y => y * y))) := by
      rw [Nat.succ_mul]
      omega
    simp only [sumList, List.map_cons, List.length_cons]
    rw [hmul, hrhs_eq]
    exact Nat.add_le_add h2 ih

/-- Discrete Cauchy-Schwarz inequality in pure `Nat`. -/
theorem nat_cauchy_schwarz (xs : List Nat) :
    sumList xs * sumList xs <= xs.length * sumList (xs.map (fun x => x * x)) := by
  induction xs with
  | nil => simp [sumList]
  | cons x ys ih =>
    have hcross := sum_sq_cross_bound x ys
    have hlhs : (x + sumList ys) * (x + sumList ys) =
        x * x + 2 * x * sumList ys + sumList ys * sumList ys := by
      have h1 := Nat.add_mul x (sumList ys) (x + sumList ys)
      have h2 := Nat.mul_add x x (sumList ys)
      have h3 := Nat.mul_add (sumList ys) x (sumList ys)
      have h4 : sumList ys * x = x * sumList ys := Nat.mul_comm (sumList ys) x
      have h5 : 2 * x * sumList ys = x * sumList ys + x * sumList ys := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hrhs : (ys.length + 1) * (x * x + sumList (ys.map (fun y => y * y))) =
        x * x + (ys.length * (x * x) + sumList (ys.map (fun y => y * y))) +
        ys.length * sumList (ys.map (fun y => y * y)) := by
      have h1 := Nat.add_mul ys.length 1 (x * x + sumList (ys.map (fun y => y * y)))
      have h2 := Nat.mul_add ys.length (x * x) (sumList (ys.map (fun y => y * y)))
      omega
    simp only [sumList, List.map_cons, List.length_cons]
    omega

theorem sum_sq_sub_eq (xs : List Nat) :
    sumList (xs.map (fun d => d * (d - 1))) + sumList xs = sumList (xs.map (fun d => d * d)) := by
  induction xs with
  | nil => simp [sumList]
  | cons d ds ih =>
    have hd : d * (d - 1) + d = d * d := by
      cases d with
      | zero => simp
      | succ k =>
        simp [Nat.mul_succ]
    simp only [sumList, List.map_cons]
    omega

/-! ## Section 2: `Fin`-Indexed Summing and Counting -/

def finList (n : Nat) : List (Fin n) := List.finRange n

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n :=
  List.mem_finRange i

theorem length_finList (n : Nat) : (finList n).length = n :=
  List.length_finRange

theorem sumList_fin_swap {m n : Nat} (f : Fin m -> Fin n -> Nat) :
    sumList ((finList m).map (fun i => sumList ((finList n).map (fun j => f i j)))) =
    sumList ((finList n).map (fun j => sumList ((finList m).map (fun i => f i j)))) := by
  have go : ∀ (xs : List (Fin m)),
      sumList (xs.map (fun i => sumList ((finList n).map (fun j => f i j)))) =
      sumList ((finList n).map (fun j => sumList (xs.map (fun i => f i j)))) := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, sumList]
      have h0 : sumList ((finList n).map (fun _ => 0)) = 0 := by
        rw [sumList_map_const]; simp
      exact h0.symm
    | cons x xs ih =>
      simp only [List.map_cons, sumList, ih]
      rw [← sumList_map_add]
  exact go (finList m)

/-- Count of elements in `xs` satisfying predicate `p`. -/
def countBool {α : Type} (p : α -> Bool) (xs : List α) : Nat :=
  sumList (xs.map (fun a => if p a then 1 else 0))

theorem countBool_le_length {α : Type} (p : α -> Bool) (xs : List α) :
    countBool p xs <= xs.length := by
  unfold countBool
  have h := sumList_map_le (fun a => if p a then 1 else 0) (fun _ => 1) xs
    (fun a _ => by cases p a <;> simp)
  rw [sumList_map_const, Nat.mul_one] at h
  exact h

theorem countBool_eq_zero_of_all_false {α : Type} (p : α -> Bool) (xs : List α)
    (h : ∀ a, a ∈ xs -> p a = false) :
    countBool p xs = 0 := by
  unfold countBool
  have h0 : sumList (xs.map (fun a => if p a then 1 else 0)) =
            sumList (xs.map (fun _ => 0)) :=
    sumList_map_eq _ _ xs (fun a ha => by rw [h a ha]; rfl)
  rw [h0, sumList_map_const, Nat.mul_zero]

theorem countBool_le_one_of_unique {α : Type} (p : α -> Bool) (xs : List α)
    (hnd : xs.Nodup)
    (huniq : ∀ a b, a ∈ xs -> b ∈ xs -> p a = true -> p b = true -> a = b) :
    countBool p xs <= 1 := by
  induction xs with
  | nil => simp [countBool, sumList]
  | cons x xs ih =>
    have hnd_x : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    unfold countBool at *
    simp only [List.map_cons, sumList]
    cases hpx : p x with
    | true =>
      have hrest : sumList (xs.map (fun a => if p a then 1 else 0)) = 0 := by
        apply countBool_eq_zero_of_all_false
        intro a ha
        cases hpa : p a with
        | false => rfl
        | true =>
          have heq : x = a := huniq x a (by simp) (by simp [ha]) hpx hpa
          exact absurd (heq ▸ ha) hnd_x
      simp [hrest]
    | false =>
      have hsub := ih hnd_xs (fun a b ha hb => huniq a b (by simp [ha]) (by simp [hb]))
      simp [hsub]

/-! ## Section 3: `K_{2,2}`-Free 0-1 Matrices and Universal KST Upper Bound -/

/-- A `0-1` matrix `M : Fin m -> Fin n -> Bool` is `K_{2,2}`-free if it has no
    `2 x 2` all-`true` submatrix. -/
def IsK22Free {m n : Nat} (M : Fin m -> Fin n -> Bool) : Prop :=
  ∀ (i1 i2 : Fin m) (j1 j2 : Fin n),
    i1 ≠ i2 -> j1 ≠ j2 ->
    M i1 j1 = true -> M i1 j2 = true -> M i2 j1 = true -> M i2 j2 = false

def rowDeg {m n : Nat} (M : Fin m -> Fin n -> Bool) (i : Fin m) : Nat :=
  countBool (fun j => M i j) (finList n)

def colDeg {m n : Nat} (M : Fin m -> Fin n -> Bool) (j : Fin n) : Nat :=
  countBool (fun i => M i j) (finList m)

def totalOnes {m n : Nat} (M : Fin m -> Fin n -> Bool) : Nat :=
  sumList ((finList m).map (fun i => rowDeg M i))

def transpose {m n : Nat} (M : Fin m -> Fin n -> Bool) : Fin n -> Fin m -> Bool :=
  fun j i => M i j

theorem transpose_isK22Free {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M) :
    IsK22Free (transpose M) := by
  intro j1 j2 i1 i2 hj hi h11 h12 h21
  exact h i1 i2 j1 j2 hi hj h11 h21 h12

theorem totalOnes_transpose {m n : Nat} (M : Fin m -> Fin n -> Bool) :
    totalOnes (transpose M) = totalOnes M := by
  unfold totalOnes rowDeg countBool transpose
  exact (sumList_fin_swap (fun i j => if M i j then 1 else 0)).symm

/-- Number of ordered distinct pairs `(j1, j2)` with both `M i j1 = true` and `M i j2 = true`. -/
def rowPairCount {m n : Nat} (M : Fin m -> Fin n -> Bool) (i : Fin m) : Nat :=
  sumList ((finList n).map (fun j1 =>
    sumList ((finList n).map (fun j2 =>
      if j1 ≠ j2 && M i j1 && M i j2 then 1 else 0))))

theorem countBool_exclude {α : Type} [DecidableEq α] (p : α -> Bool) (a0 : α) (xs : List α)
    (hnd : xs.Nodup) (hmem : a0 ∈ xs) (hp : p a0 = true) :
    sumList (xs.map (fun a => if a ≠ a0 && p a then 1 else 0)) + 1 = countBool p xs := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    have hnd_x : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    unfold countBool
    simp only [List.map_cons, sumList]
    by_cases hx : x = a0
    · subst hx
      have hrest : sumList (xs.map (fun a => if a ≠ x && p a then 1 else 0)) =
                   sumList (xs.map (fun a => if p a then 1 else 0)) :=
        sumList_map_eq _ _ xs (fun a ha => by
          have hne : a ≠ x := fun heq => hnd_x (heq ▸ ha)
          simp [hne])
      simp only [hp, ne_eq, not_true_eq_false, decide_false, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, Nat.zero_add, hrest]
      exact Nat.add_comm _ 1
    · have hm : a0 ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl heq => exact absurd heq.symm hx
        | inr hm => exact hm
      have hrec := ih hnd_xs hm
      unfold countBool at hrec
      simp only [hx, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      have h01 : (if p x = true then 1 else 0) <= 1 := by cases p x <;> decide
      have hsub_le : sumList (xs.map (fun a => if (decide (¬a = a0) && p a) = true then 1 else 0)) + 1 =
          sumList (xs.map (fun a => if p a = true then 1 else 0)) := hrec
      cases hpx : p x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem rowPairCount_eq {m n : Nat} (M : Fin m -> Fin n -> Bool) (i : Fin m) :
    rowPairCount M i = rowDeg M i * (rowDeg M i - 1) := by
  unfold rowPairCount
  have hinner : ∀ j1 ∈ finList n,
      sumList ((finList n).map (fun j2 =>
        if j1 ≠ j2 && M i j1 && M i j2 then 1 else 0)) =
      if M i j1 then rowDeg M i - 1 else 0 := by
    intro j1 hj1
    cases hM : M i j1 with
    | false =>
      simp only [Bool.and_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      rw [sumList_map_const, Nat.mul_zero]
    | true =>
      have hrew : sumList (List.map (fun j2 => if (decide (j1 ≠ j2) && true && M i j2) = true then 1 else 0) (finList n)) =
          sumList (List.map (fun j2 => if (decide (j2 ≠ j1) && M i j2) = true then 1 else 0) (finList n)) := by
        apply sumList_map_eq
        intro j2 _
        by_cases hne : j1 = j2
        · subst hne; simp
        · have hne2 : j2 ≠ j1 := fun h => hne h.symm
          simp [hne, hne2]
      have hex := countBool_exclude (fun j2 => M i j2) j1 (finList n)
        (List.nodup_finRange n) hj1 hM
      rw [hrew]
      change sumList (List.map (fun j2 => if (decide (j2 ≠ j1) && M i j2) = true then 1 else 0) (finList n)) =
          rowDeg M i - 1
      unfold rowDeg
      omega
  rw [sumList_map_eq _ (fun j1 => if M i j1 then rowDeg M i - 1 else 0) (finList n) hinner]
  have hmul : ∀ (xs : List (Fin n)) (c : Nat),
      sumList (xs.map (fun j1 => if M i j1 then c else 0)) = countBool (fun j1 => M i j1) xs * c := by
    intro xs c
    induction xs with
    | nil => simp [countBool, sumList]
    | cons x xs ih =>
      unfold countBool at *
      simp only [List.map_cons, sumList, ih]
      by_cases hmx : M i x = true <;> simp [hmx, Nat.add_mul]
  exact hmul (finList n) (rowDeg M i - 1)

theorem sum_ordered_distinct_pairs (n : Nat) :
    sumList ((finList n).map (fun j1 =>
      sumList ((finList n).map (fun j2 => if j1 ≠ j2 then 1 else 0)))) = n * (n - 1) := by
  have hinner : ∀ j1 ∈ finList n,
      sumList ((finList n).map (fun j2 => if j1 ≠ j2 then 1 else 0)) = n - 1 := by
    intro j1 hj1
    have heq := sumList_map_eq
      (fun j2 => if j1 ≠ j2 then 1 else 0)
      (fun j2 => if j2 ≠ j1 && true then 1 else 0)
      (finList n)
      (fun j2 _ => by
        by_cases h : j1 = j2
        · subst h; simp
        · have h2 : j2 ≠ j1 := fun he => h he.symm
          simp [h, h2])
    rw [heq]
    have hex := countBool_exclude (fun _ : Fin n => true) j1 (finList n)
      (List.nodup_finRange n) hj1 rfl
    have hcnt : countBool (fun _ : Fin n => true) (finList n) = n := by
      unfold countBool
      simp only [↓reduceIte]
      rw [sumList_map_const, length_finList, Nat.mul_one]
    omega
  rw [sumList_map_eq _ (fun _ => n - 1) (finList n) hinner]
  rw [sumList_map_const, length_finList]

/-- Core double-counting theorem: in any `K_{2,2}`-free `m x n` matrix,
    `∑_i d_i * (d_i - 1) <= n * (n - 1)`. -/
theorem k22_free_double_count {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M) :
    sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) <= n * (n - 1) := by
  have hsum_eq :
      sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) =
      sumList ((finList n).map (fun j1 =>
        sumList ((finList n).map (fun j2 =>
          sumList ((finList m).map (fun i =>
            if j1 ≠ j2 && M i j1 && M i j2 then 1 else 0)))))) := by
    rw [sumList_map_eq _ (fun i => rowPairCount M i) (finList m) (fun i _ => (rowPairCount_eq M i).symm)]
    unfold rowPairCount
    rw [sumList_fin_swap]
    apply sumList_map_eq
    intro j1 _
    rw [sumList_fin_swap]
  rw [hsum_eq, ← sum_ordered_distinct_pairs n]
  apply sumList_map_le
  intro j1 _
  apply sumList_map_le
  intro j2 _
  by_cases hj : j1 = j2
  · subst hj
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_map_const, Nat.mul_zero]
    exact Nat.le_refl 0
  · simp only [hj, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    exact countBool_le_one_of_unique (fun i => M i j1 && M i j2) (finList m)
      (List.nodup_finRange m)
      (fun i1 i2 _ _ ha hb => by
        by_cases heq : i1 = i2
        · exact heq
        · have h11 : M i1 j1 = true := (Bool.and_eq_true _ _).mp ha |>.1
          have h12 : M i1 j2 = true := (Bool.and_eq_true _ _).mp ha |>.2
          have h21 : M i2 j1 = true := (Bool.and_eq_true _ _).mp hb |>.1
          have h22 : M i2 j2 = true := (Bool.and_eq_true _ _).mp hb |>.2
          have hfalse := h i1 i2 j1 j2 heq hj h11 h12 h21
          rw [h22] at hfalse
          exact Bool.noConfusion hfalse)

/-- Universal Kővári-Sós-Turán (KST) quadratic upper bound (row form):
    for ALL `m, n : Nat` and ANY `K_{2,2}`-free `m x n` Boolean matrix with `e` ones,
    `e * (e - m) <= m * n * (n - 1)`. -/
theorem kst_k22_upper_bound {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M) :
    let e := totalOnes M
    e * (e - m) <= m * (n * (n - 1)) := by
  intro e
  have hcs := nat_cauchy_schwarz ((finList m).map (fun i => rowDeg M i))
  simp only [List.length_map, length_finList, List.map_map] at hcs
  have hdc := k22_free_double_count M h
  have hsq := sum_sq_sub_eq ((finList m).map (fun i => rowDeg M i))
  simp only [List.map_map] at hsq
  have he_def : e = sumList ((finList m).map (fun i => rowDeg M i)) := rfl
  have hcs' : e * e <= m * (sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) + e) := by
    rw [← hsq] at hcs
    exact hcs
  have hmul_dc : m * sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) <= m * (n * (n - 1)) :=
    Nat.mul_le_mul_left m hdc
  have hdist : m * (sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) + e) =
      m * sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) + m * e :=
    Nat.mul_add m _ e
  rw [hdist] at hcs'
  have hem : e * m = m * e := Nat.mul_comm e m
  by_cases hle : m <= e
  · have hsub : e * (e - m) + e * m = e * e := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have : e * (e - m) <= m * sumList ((finList m).map (fun i => rowDeg M i * (rowDeg M i - 1))) := by
      omega
    exact Nat.le_trans this hmul_dc
  · have : e - m = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [this, Nat.mul_zero]
    exact Nat.zero_le _

/-- Universal KST quadratic upper bound (column form, via transpose). -/
theorem kst_k22_upper_bound_col {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M) :
    let e := totalOnes M
    e * (e - n) <= n * (m * (m - 1)) := by
  have ht := kst_k22_upper_bound (transpose M) (transpose_isK22Free M h)
  rw [totalOnes_transpose] at ht
  exact ht

/-- Reiman projective-plane upper bound: for ALL `q : Nat`, any `K_{2,2}`-free
    `(q^2 + q + 1) x (q^2 + q + 1)` Boolean matrix has at most `(q + 1) * (q^2 + q + 1)` ones. -/
theorem reiman_projective_upper_bound (q : Nat)
    (M : Fin (q * q + q + 1) -> Fin (q * q + q + 1) -> Bool)
    (h : IsK22Free M) :
    totalOnes M <= (q + 1) * (q * q + q + 1) := by
  let n := q * q + q + 1
  have hkst := kst_k22_upper_bound M h
  have hge_false : (q + 1) * n + 1 <= totalOnes M -> False := by
    intro hge
    have hsub_ge : q * n + 1 <= totalOnes M - n := by
      have : (q + 1) * n = q * n + n := Nat.succ_mul q n
      omega
    have hprod_ge : ((q + 1) * n + 1) * (q * n + 1) <= totalOnes M * (totalOnes M - n) :=
      Nat.mul_le_mul hge hsub_ge
    have hexact : ((q + 1) * n) * (q * n) = n * (n * (n - 1)) := by
      have h1 : (q + 1) * n * (q * n) = (q * q + q) * (n * n) := by
        have ha : (q + 1) * q = q * q + q := by
          rw [Nat.add_mul, Nat.one_mul]
        calc (q + 1) * n * (q * n)
            = ((q + 1) * q) * (n * n) := by
              simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ = (q * q + q) * (n * n) := by rw [ha]
      have hn1 : n - 1 = q * q + q := by omega
      rw [h1, hn1]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hstrict : ((q + 1) * n) * (q * n) < ((q + 1) * n + 1) * (q * n + 1) := by
      have h1 : ((q + 1) * n + 1) * (q * n + 1) =
          ((q + 1) * n) * (q * n) + (q + 1) * n + q * n + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hkst' : totalOnes M * (totalOnes M - n) <= n * (n * (n - 1)) := hkst
    omega
  change totalOnes M <= (q + 1) * n
  by_cases hle : totalOnes M <= (q + 1) * n
  · exact hle
  · exact False.elim (hge_false (by omega))

/-! ## Section 4: Explicit Projective Plane `PG(2, p)` Construction for ALL Primes `p` -/

/-- Elementary primality predicate (zero imports). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 <= p ∧ ∀ a b : Nat, p ∣ a * b -> p ∣ a ∨ p ∣ b

/-- Modular linear cancellation for primes:
    if `p` is prime and `a % p ≠ 0`, then `a * x % p = a * y % p` implies `x % p = y % p`. -/
theorem prime_mul_cancel_mod (p a x y : Nat) (hp : IsPrimeNat p)
    (ha : a % p ≠ 0) (heq : (a * x) % p = (a * y) % p) :
    x % p = y % p := by
  have hpos : 0 < p := by have := hp.1; omega
  have hnot_dvd_a : ¬ p ∣ a := by
    intro hdvd
    exact ha (Nat.mod_eq_zero_of_dvd hdvd)
  have hstep : ∀ u v : Nat, v <= u -> (a * u) % p = (a * v) % p -> u % p = v % p := by
    intro u v hle hmod
    have hdvd_diff : p ∣ a * (u - v) := by
      have hmul_sub : a * (u - v) = a * u - a * v := Nat.mul_sub a u v
      rw [hmul_sub]
      have hsub_le : a * v <= a * u := Nat.mul_le_mul_left a hle
      have : (a * u - a * v) % p = 0 := by
        have h1 : a * u = p * (a * u / p) + (a * u) % p := by
          have := Nat.div_add_mod (a * u) p
          omega
        have h2 : a * v = p * (a * v / p) + (a * v) % p := by
          have := Nat.div_add_mod (a * v) p
          omega
        rw [Nat.mul_comm p (a * u / p)] at h1
        rw [Nat.mul_comm p (a * v / p)] at h2
        have hd_le : (a * v) / p <= (a * u) / p := Nat.div_le_div_right hsub_le
        have hdiff_eq : a * u - a * v = ((a * u) / p - (a * v) / p) * p := by
          have := Nat.sub_mul ((a * u) / p) ((a * v) / p) p
          omega
        rw [hdiff_eq]
        exact Nat.mul_mod_left _ p
      exact Nat.dvd_of_mod_eq_zero this
    have hdvd_uv : p ∣ (u - v) := by
      cases hp.2 a (u - v) hdvd_diff with
      | inl hpa => exact absurd hpa hnot_dvd_a
      | inr hpuv => exact hpuv
    rcases hdvd_uv with ⟨k, hk⟩
    have hu : u = v + p * k := by omega
    rw [hu, Nat.add_mul_mod_self_left]
  by_cases hle : y <= x
  · exact hstep x y hle heq
  · exact (hstep y x (by omega) heq.symm).symm

/-- Canonical encoding of the `p^2 + p + 1` points / lines of `PG(2, p)` into `Fin (p*p + p + 1)`:
    - `k < p * p`        : affine point `(k / p, k % p)` / non-vertical line `y = (k / p) * x + (k % p)`
    - `p * p <= k < p*p+p`: slope point `m = k - p * p` / vertical line `x = k - p * p`
    - `k = p * p + p`    : point at infinity `∞` / line at infinity `L_∞`. -/
def pg2Inc (p : Nat) (line pt : Fin (p * p + p + 1)) : Bool :=
  let l := line.val
  let t := pt.val
  if l < p * p then
    let c := l / p
    let d := l % p
    if t < p * p then
      let x := t / p
      let y := t % p
      y == (c * x + d) % p
    else if t < p * p + p then
      (t - p * p) == c
    else
      false
  else if l < p * p + p then
    let a := l - p * p
    if t < p * p then
      (t / p) == a
    else if t < p * p + p then
      false
    else
      true
  else
    if t < p * p then
      false
    else
      true

/-- Helper: `c * x1 + d ≡ c * x2 + d (mod p)` cancellation. -/
theorem mod_add_cancel_right (p u v d : Nat) (h : (u + d) % p = (v + d) % p) :
    u % p = v % p := by
  by_cases hp : p = 0
  · subst hp; simp at h; omega
  · have h1 : (u % p + d % p) % p = (v % p + d % p) % p := by
      simpa [Nat.add_mod] using h
    have hlt_u : u % p < p := Nat.mod_lt u (by omega)
    have hlt_v : v % p < p := Nat.mod_lt v (by omega)
    have hlt_d : d % p < p := Nat.mod_lt d (by omega)
    have hcase : ∀ a b : Nat, a < p -> b < p -> (a + d % p) % p = (b + d % p) % p -> a = b := by
      intro a b ha hb hab
      have hma : (a + d % p) % p = if a + d % p < p then a + d % p else a + d % p - p := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      have hmb : (b + d % p) % p = if b + d % p < p then b + d % p else b + d % p - p := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hma, hmb] at hab
      split at hab <;> split at hab <;> omega
    exact hcase (u % p) (v % p) hlt_u hlt_v h1

/-- Helper: subtraction in `Z_p` cancellation for distinct non-vertical lines. -/
theorem nonvert_unique_x (p c1 d1 c2 d2 x1 x2 : Nat)
    (hp : IsPrimeNat p)
    (hc1 : c1 < p) (hc2 : c2 < p) (hcne : c1 ≠ c2)
    (h1 : (c1 * x1 + d1) % p = (c2 * x1 + d2) % p)
    (h2 : (c1 * x2 + d1) % p = (c2 * x2 + d2) % p) :
    x1 % p = x2 % p := by
  have hdiff_cancel : ∀ ca cb da db : Nat, cb < ca -> ca < p ->
      (ca * x1 + da) % p = (cb * x1 + db) % p ->
      (ca * x2 + da) % p = (cb * x2 + db) % p ->
      x1 % p = x2 % p := by
    intro ca cb da db hlt hca hE1 hE2
    let diff := ca - cb
    have hdiff_mod : diff % p ≠ 0 := by
      have : diff % p = diff := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
    have hrewrite : ∀ x : Nat, (ca * x + da) = diff * x + (cb * x + da) := by
      intro x
      have : ca = diff + cb := by omega
      calc ca * x + da
          = (diff + cb) * x + da := by rw [← this]
        _ = diff * x + cb * x + da := by rw [Nat.add_mul]
        _ = diff * x + (cb * x + da) := by omega
    have hstep1 : (diff * x1 + db) % p = (diff * x2 + db) % p := by
      have ha1 : (diff * x1 + (cb * x1 + da)) % p = (cb * x1 + db) % p := by
        rw [← hrewrite x1]; exact hE1
      have ha2 : (diff * x2 + (cb * x2 + da)) % p = (cb * x2 + db) % p := by
        rw [← hrewrite x2]; exact hE2
      have hb1 : (diff * x1 + da) % p = db % p := by
        have : (diff * x1 + da + cb * x1) % p = (db + cb * x1) % p := by
          have : diff * x1 + da + cb * x1 = diff * x1 + (cb * x1 + da) := by omega
          have : db + cb * x1 = cb * x1 + db := by omega
          rw [‹diff * x1 + da + cb * x1 = _›, ‹db + cb * x1 = _›]; exact ha1
        exact mod_add_cancel_right p (diff * x1 + da) db (cb * x1) this
      have hb2 : (diff * x2 + da) % p = db % p := by
        have : (diff * x2 + da + cb * x2) % p = (db + cb * x2) % p := by
          have : diff * x2 + da + cb * x2 = diff * x2 + (cb * x2 + da) := by omega
          have : db + cb * x2 = cb * x2 + db := by omega
          rw [‹diff * x2 + da + cb * x2 = _›, ‹db + cb * x2 = _›]; exact ha2
        exact mod_add_cancel_right p (diff * x2 + da) db (cb * x2) this
      have hda_eq : (diff * x1 + da) % p = (diff * x2 + da) % p := hb1.trans hb2.symm
      have hd_eq : (diff * x1) % p = (diff * x2) % p :=
        mod_add_cancel_right p (diff * x1) (diff * x2) da hda_eq
      rw [Nat.add_mod, hd_eq, ← Nat.add_mod]
    have hmul_eq : (diff * x1) % p = (diff * x2) % p :=
      mod_add_cancel_right p (diff * x1) (diff * x2) db hstep1
    exact prime_mul_cancel_mod p diff x1 x2 hp hdiff_mod hmul_eq
  by_cases hlt : c2 < c1
  · exact hdiff_cancel c1 c2 d1 d2 hlt hc1 h1 h2
  · exact hdiff_cancel c2 c1 d2 d1 (by omega) hc2 h1.symm h2.symm

/-- For ALL primes `p : Nat`, the `PG(2, p)` incidence matrix is `K_{2,2}`-free. -/
theorem pg2_prime_is_k22_free (p : Nat) (hp : IsPrimeNat p) :
    IsK22Free (pg2Inc p) := by
  have hpos : 0 < p := by have := hp.1; omega
  intro l1 l2 t1 t2 hl ht h11 h12 h21
  suffices hnot : pg2Inc p l2 t2 = true -> False by
    cases h : pg2Inc p l2 t2 with
    | false => rfl
    | true => exact absurd h hnot
  intro h22
  have hne_l : l1.val ≠ l2.val := fun heq => hl (Fin.ext heq)
  have hne_t : t1.val ≠ t2.val := fun heq => ht (Fin.ext heq)
  have div_mod_inj : ∀ a b : Nat, a / p = b / p -> a % p = b % p -> a = b := by
    intro a b hd hm
    have ha := Nat.div_add_mod a p
    have hb := Nat.div_add_mod b p
    rw [hd, hm] at ha
    exact ha.symm.trans hb
  unfold pg2Inc at h11 h12 h21 h22
  by_cases hl1 : l1.val < p * p
  · simp only [hl1, ↓reduceIte] at h11 h12
    by_cases hl2 : l2.val < p * p
    · simp only [hl2, ↓reduceIte] at h21 h22
      have hc1_lt : l1.val / p < p := Nat.div_lt_of_lt_mul hl1
      have hc2_lt : l2.val / p < p := Nat.div_lt_of_lt_mul hl2
      have hd1_lt : l1.val % p < p := Nat.mod_lt _ hpos
      have hd2_lt : l2.val % p < p := Nat.mod_lt _ hpos
      by_cases hc : l1.val / p = l2.val / p
      · -- Parallel non-vertical lines: share only slope point `l1/p + p*p`.
        have hdne : l1.val % p ≠ l2.val % p := fun hdeq => hne_l (div_mod_inj _ _ hc hdeq)
        have honly : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then (t.val % p == (l1.val / p * (t.val / p) + l1.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l1.val / p) else false) = true ->
            (if t.val < p * p then (t.val % p == (l2.val / p * (t.val / p) + l2.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l2.val / p) else false) = true ->
            t.val = p * p + l1.val / p := by
          intro t ha hb
          by_cases htlt : t.val < p * p
          · simp only [htlt, ↓reduceIte, beq_iff_eq] at ha hb
            rw [← hc] at hb
            have hmod : (l1.val / p * (t.val / p) + l1.val % p) % p =
                        (l1.val / p * (t.val / p) + l2.val % p) % p := ha.symm.trans hb
            have hdeq : l1.val % p % p = l2.val % p % p := by
              have h1 := mod_add_cancel_right p (l1.val % p) (l2.val % p) (l1.val / p * (t.val / p))
                (by simpa [Nat.add_comm] using hmod)
              exact h1
            rw [Nat.mod_eq_of_lt hd1_lt, Nat.mod_eq_of_lt hd2_lt] at hdeq
            exact absurd hdeq hdne
          · simp only [htlt, ↓reduceIte] at ha hb
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, beq_iff_eq] at ha hb; omega
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
        exact hne_t ((honly t1 h11 h21).trans (honly t2 h12 h22).symm)
      · -- Non-parallel non-vertical lines: share unique affine point.
        have haff : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then (t.val % p == (l1.val / p * (t.val / p) + l1.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l1.val / p) else false) = true ->
            (if t.val < p * p then (t.val % p == (l2.val / p * (t.val / p) + l2.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l2.val / p) else false) = true ->
            t.val < p * p := by
          intro t ha hb
          by_cases hge : t.val < p * p
          · exact hge
          · simp only [hge, ↓reduceIte] at ha hb
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, beq_iff_eq] at ha hb
              exact absurd (ha.symm.trans hb) hc
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
        have ht1_lt := haff t1 h11 h21
        have ht2_lt := haff t2 h12 h22
        simp only [ht1_lt, ↓reduceIte, beq_iff_eq] at h11 h21
        simp only [ht2_lt, ↓reduceIte, beq_iff_eq] at h12 h22
        have hxmod := nonvert_unique_x p (l1.val / p) (l1.val % p) (l2.val / p) (l2.val % p)
          (t1.val / p) (t2.val / p) hp hc1_lt hc2_lt hc
          (h11.symm.trans h21) (h12.symm.trans h22)
        rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ht1_lt),
            Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ht2_lt)] at hxmod
        have hymod : t1.val % p = t2.val % p := by
          rw [h11, h12, hxmod]
        exact hne_t (div_mod_inj _ _ hxmod hymod)
    · simp only [hl2, ↓reduceIte] at h21 h22
      by_cases hl2v : l2.val < p * p + p
      · -- l1 non-vertical, l2 vertical: intersect uniquely at `(a, (c*a + d) % p)`.
        simp only [hl2v, ↓reduceIte] at h21 h22
        have hpt : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then (t.val % p == (l1.val / p * (t.val / p) + l1.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l1.val / p) else false) = true ->
            (if t.val < p * p then (t.val / p == l2.val - p * p)
             else if t.val < p * p + p then false else true) = true ->
            t.val / p = l2.val - p * p ∧
            t.val % p = (l1.val / p * (l2.val - p * p) + l1.val % p) % p := by
          intro t ha hb
          by_cases htlt : t.val < p * p
          · simp only [htlt, ↓reduceIte, beq_iff_eq] at ha hb
            exact ⟨hb, by rw [ha, hb]⟩
          · simp only [htlt, ↓reduceIte] at ha hb
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at hb
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
        obtain ⟨hx1, hy1⟩ := hpt t1 h11 h21
        obtain ⟨hx2, hy2⟩ := hpt t2 h12 h22
        exact hne_t (div_mod_inj _ _ (hx1.trans hx2.symm) (hy1.trans hy2.symm))
      · -- l1 non-vertical, l2 = L_∞: intersect uniquely at slope point `p*p + l1/p`.
        simp only [hl2v, ↓reduceIte] at h21 h22
        have hpt : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then (t.val % p == (l1.val / p * (t.val / p) + l1.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l1.val / p) else false) = true ->
            (if t.val < p * p then false else true) = true ->
            t.val = p * p + l1.val / p := by
          intro t ha hb
          by_cases htlt : t.val < p * p
          · simp only [htlt, ↓reduceIte, Bool.false_eq_true] at hb
          · simp only [htlt, ↓reduceIte] at ha
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, beq_iff_eq] at ha; omega
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
        exact hne_t ((hpt t1 h11 h21).trans (hpt t2 h12 h22).symm)
  · simp only [hl1, ↓reduceIte] at h11 h12
    by_cases hl1v : l1.val < p * p + p
    · simp only [hl1v, ↓reduceIte] at h11 h12
      by_cases hl2 : l2.val < p * p
      · -- l1 vertical, l2 non-vertical: symmetric unique intersection.
        simp only [hl2, ↓reduceIte] at h21 h22
        have hpt : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then (t.val / p == l1.val - p * p)
             else if t.val < p * p + p then false else true) = true ->
            (if t.val < p * p then (t.val % p == (l2.val / p * (t.val / p) + l2.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l2.val / p) else false) = true ->
            t.val / p = l1.val - p * p ∧
            t.val % p = (l2.val / p * (l1.val - p * p) + l2.val % p) % p := by
          intro t ha hb
          by_cases htlt : t.val < p * p
          · simp only [htlt, ↓reduceIte, beq_iff_eq] at ha hb
            exact ⟨ha, by rw [hb, ha]⟩
          · simp only [htlt, ↓reduceIte] at ha hb
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at hb
        obtain ⟨hx1, hy1⟩ := hpt t1 h11 h21
        obtain ⟨hx2, hy2⟩ := hpt t2 h12 h22
        exact hne_t (div_mod_inj _ _ (hx1.trans hx2.symm) (hy1.trans hy2.symm))
      · simp only [hl2, ↓reduceIte] at h21 h22
        by_cases hl2v : l2.val < p * p + p
        · -- Both vertical and distinct: intersect only at `∞` (`p*p + p`).
          simp only [hl2v, ↓reduceIte] at h21 h22
          have hpt : ∀ t : Fin (p * p + p + 1),
              (if t.val < p * p then (t.val / p == l1.val - p * p)
               else if t.val < p * p + p then false else true) = true ->
              (if t.val < p * p then (t.val / p == l2.val - p * p)
               else if t.val < p * p + p then false else true) = true ->
              t.val = p * p + p := by
            intro t ha hb
            by_cases htlt : t.val < p * p
            · simp only [htlt, ↓reduceIte, beq_iff_eq] at ha hb; omega
            · simp only [htlt, ↓reduceIte] at ha hb
              by_cases htm : t.val < p * p + p
              · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
              · have := t.isLt; omega
          exact hne_t ((hpt t1 h11 h21).trans (hpt t2 h12 h22).symm)
        · -- l1 vertical, l2 = L_∞: intersect only at `∞`.
          simp only [hl2v, ↓reduceIte] at h21 h22
          have hpt : ∀ t : Fin (p * p + p + 1),
              (if t.val < p * p then (t.val / p == l1.val - p * p)
               else if t.val < p * p + p then false else true) = true ->
              (if t.val < p * p then false else true) = true ->
              t.val = p * p + p := by
            intro t ha hb
            by_cases htlt : t.val < p * p
            · simp only [htlt, ↓reduceIte, Bool.false_eq_true] at hb
            · simp only [htlt, ↓reduceIte] at ha
              by_cases htm : t.val < p * p + p
              · simp only [htm, ↓reduceIte, Bool.false_eq_true] at ha
              · have := t.isLt; omega
          exact hne_t ((hpt t1 h11 h21).trans (hpt t2 h12 h22).symm)
    · -- l1 = L_∞: l2 is either non-vertical (unique slope pt) or vertical (unique `∞`).
      simp only [hl1v, ↓reduceIte] at h11 h12
      by_cases hl2 : l2.val < p * p
      · simp only [hl2, ↓reduceIte] at h21 h22
        have hpt : ∀ t : Fin (p * p + p + 1),
            (if t.val < p * p then false else true) = true ->
            (if t.val < p * p then (t.val % p == (l2.val / p * (t.val / p) + l2.val % p) % p)
             else if t.val < p * p + p then (t.val - p * p == l2.val / p) else false) = true ->
            t.val = p * p + l2.val / p := by
          intro t ha hb
          by_cases htlt : t.val < p * p
          · simp only [htlt, ↓reduceIte, Bool.false_eq_true] at ha
          · simp only [htlt, ↓reduceIte] at hb
            by_cases htm : t.val < p * p + p
            · simp only [htm, ↓reduceIte, beq_iff_eq] at hb; omega
            · simp only [htm, ↓reduceIte, Bool.false_eq_true] at hb
        exact hne_t ((hpt t1 h11 h21).trans (hpt t2 h12 h22).symm)
      · simp only [hl2, ↓reduceIte] at h21 h22
        by_cases hl2v : l2.val < p * p + p
        · simp only [hl2v, ↓reduceIte] at h21 h22
          have hpt : ∀ t : Fin (p * p + p + 1),
              (if t.val < p * p then false else true) = true ->
              (if t.val < p * p then (t.val / p == l2.val - p * p)
               else if t.val < p * p + p then false else true) = true ->
              t.val = p * p + p := by
            intro t ha hb
            by_cases htlt : t.val < p * p
            · simp only [htlt, ↓reduceIte, Bool.false_eq_true] at ha
            · simp only [htlt, ↓reduceIte] at hb
              by_cases htm : t.val < p * p + p
              · simp only [htm, ↓reduceIte, Bool.false_eq_true] at hb
              · have := t.isLt; omega
          exact hne_t ((hpt t1 h11 h21).trans (hpt t2 h12 h22).symm)
        · have := l1.isLt; have := l2.isLt; omega

/-- Helper: count of `x ∈ range k` matching `f x` equals `sumList ((List.range k).map ...)`. -/
def countRange (k : Nat) (p : Nat -> Bool) : Nat :=
  sumList ((List.range k).map (fun x => if p x then 1 else 0))

theorem countBool_finList_eq_countRange (n : Nat) (p : Nat -> Bool) :
    countBool (fun i : Fin n => p i.val) (finList n) = countRange n p := by
  unfold countBool countRange finList
  have hval : (List.finRange n).map Fin.val = List.range n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.finRange_succ_last, List.map_append, List.map_singleton,
        List.range_succ, List.map_map]
      have hcomp : List.map (Fin.val ∘ Fin.castSucc) (List.finRange k) =
                   List.map Fin.val (List.finRange k) := by
        apply List.map_congr_left
        intro i _
        rfl
      rw [hcomp, ih]
      rfl
  rw [← hval, List.map_map]
  rfl

theorem countRange_add (a b : Nat) (p : Nat -> Bool) :
    countRange (a + b) p = countRange a p + sumList ((List.range b).map (fun i => if p (a + i) then 1 else 0)) := by
  unfold countRange
  rw [List.range_add, List.map_append, sumList_append, List.map_map]
  rfl

theorem countRange_eq_one_of_unique (k target : Nat) (ht : target < k) :
    sumList ((List.range k).map (fun x => if x == target then 1 else 0)) = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, sumList_append]
    simp only [List.map_singleton, sumList, Nat.add_zero]
    by_cases heq : m = target
    · subst heq
      have h0 : sumList ((List.range m).map (fun x => if x == m then 1 else 0)) = 0 := by
        have := sumList_map_eq (fun x => if x == m then 1 else 0) (fun _ => 0) (List.range m)
          (fun x hx => by
            have hlt : x < m := List.mem_range.mp hx
            have hne : x ≠ m := by omega
            simp [hne])
        rw [this, sumList_map_const, Nat.mul_zero]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [h0, Nat.zero_add]
    · have hlt : target < m := by omega
      have hbeq : (m == target) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hlt

theorem countRange_affine_line (p c d : Nat) (hp : 0 < p) :
    sumList ((List.range (p * p)).map (fun t => if t % p == (c * (t / p) + d) % p then 1 else 0)) = p := by
  have go : ∀ k : Nat,
      sumList ((List.range (k * p)).map (fun t => if t % p == (c * (t / p) + d) % p then 1 else 0)) = k := by
    intro k
    induction k with
    | zero => simp [sumList]
    | succ m ih =>
      have hadd : (m + 1) * p = m * p + p := Nat.succ_mul m p
      rw [hadd, List.range_add, List.map_append, sumList_append, ih, List.map_map]
      change m + sumList ((List.range p).map (fun i =>
            if (m * p + i) % p == (c * ((m * p + i) / p) + d) % p then 1 else 0)) = m + 1
      have hblock :
          sumList ((List.range p).map (fun i =>
            if (m * p + i) % p == (c * ((m * p + i) / p) + d) % p then 1 else 0)) =
          sumList ((List.range p).map (fun i =>
            if i == (c * m + d) % p then 1 else 0)) := by
        apply sumList_map_eq
        intro i hi
        have hilt : i < p := List.mem_range.mp hi
        have hmod : (m * p + i) % p = i := by
          rw [Nat.mul_comm m p, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
        have hdiv : (m * p + i) / p = m := by
          rw [Nat.mul_comm m p, Nat.mul_add_div hp, Nat.div_eq_of_lt hilt, Nat.add_zero]
        simp [hmod, hdiv]
      rw [hblock, countRange_eq_one_of_unique p ((c * m + d) % p) (Nat.mod_lt _ hp)]
  exact go p

theorem countRange_vert_line (p a : Nat) (hp : 0 < p) (ha : a < p) :
    sumList ((List.range (p * p)).map (fun t => if t / p == a then 1 else 0)) = p := by
  have go : ∀ k : Nat,
      sumList ((List.range (k * p)).map (fun t => if t / p == a then 1 else 0)) =
      if a < k then p else 0 := by
    intro k
    induction k with
    | zero => simp [sumList]
    | succ m ih =>
      have hadd : (m + 1) * p = m * p + p := Nat.succ_mul m p
      rw [hadd, List.range_add, List.map_append, sumList_append, ih, List.map_map]
      change (if a < m then p else 0) +
          sumList ((List.range p).map (fun i => if (m * p + i) / p == a then 1 else 0)) =
          if a < m + 1 then p else 0
      have hblock :
          sumList ((List.range p).map (fun i => if (m * p + i) / p == a then 1 else 0)) =
          if m = a then p else 0 := by
        have heq := sumList_map_eq
          (fun i => if (m * p + i) / p == a then 1 else 0)
          (fun _ => if m = a then 1 else 0)
          (List.range p)
          (fun i hi => by
            have hilt : i < p := List.mem_range.mp hi
            have hdiv : (m * p + i) / p = m := by
              rw [Nat.mul_comm m p, Nat.mul_add_div hp, Nat.div_eq_of_lt hilt, Nat.add_zero]
            rw [hdiv]
            by_cases hm : m = a <;> simp [hm])
        rw [heq, sumList_map_const, List.length_range]
        split <;> simp
      rw [hblock]
      by_cases hm : m = a
      · subst hm; simp
      · by_cases hlt : a < m
        · have : a < m + 1 := by omega
          simp [hm, hlt, this]
        · have : ¬ (a < m + 1) := by omega
          simp [hm, hlt, this]
  rw [go p]
  simp [ha]

/-- Every line of `PG(2, p)` contains EXACTLY `p + 1` points. -/
theorem pg2_row_deg_eq (p : Nat) (hp : 0 < p) (l : Fin (p * p + p + 1)) :
    rowDeg (pg2Inc p) l = p + 1 := by
  unfold rowDeg
  let pred : Nat -> Bool := fun t =>
    if l.val < p * p then
      if t < p * p then (t % p == (l.val / p * (t / p) + l.val % p) % p)
      else if t < p * p + p then (t - p * p == l.val / p) else false
    else if l.val < p * p + p then
      if t < p * p then (t / p == l.val - p * p)
      else if t < p * p + p then false else true
    else if t < p * p then false else true
  have hfn : (fun j : Fin (p * p + p + 1) => pg2Inc p l j) = (fun j : Fin (p * p + p + 1) => pred j.val) := by
    funext j
    rfl
  rw [hfn]
  rw [countBool_finList_eq_countRange (p * p + p + 1) pred]
  rw [countRange_add (p * p + p) 1 pred]
  rw [countRange_add (p * p) p pred]
  dsimp only [pred]
  by_cases hl : l.val < p * p
  · simp only [hl, ↓reduceIte]
    have h1 :
        countRange (p * p) (fun t =>
          if t < p * p then (t % p == (l.val / p * (t / p) + l.val % p) % p)
          else if t < p * p + p then (t - p * p == l.val / p) else false) = p := by
      unfold countRange
      rw [sumList_map_eq _ (fun t => if t % p == (l.val / p * (t / p) + l.val % p) % p then 1 else 0)
        (List.range (p * p)) (fun t ht => by simp [List.mem_range.mp ht])]
      exact countRange_affine_line p (l.val / p) (l.val % p) hp
    have h2 :
        sumList ((List.range p).map (fun i =>
          if (if p * p + i < p * p then (p * p + i) % p == (l.val / p * ((p * p + i) / p) + l.val % p) % p
              else if p * p + i < p * p + p then p * p + i - p * p == l.val / p else false) then 1 else 0)) = 1 := by
      rw [sumList_map_eq _ (fun i => if i == l.val / p then 1 else 0) (List.range p)
        (fun i hi => by
          have hilt : i < p := List.mem_range.mp hi
          have hge : ¬ (p * p + i < p * p) := by omega
          have hlt2 : p * p + i < p * p + p := by omega
          simp [hge, hlt2])]
      exact countRange_eq_one_of_unique p (l.val / p) (Nat.div_lt_of_lt_mul hl)
    have h3 :
        sumList ((List.range 1).map (fun i =>
          if (if p * p + p + i < p * p then (p * p + p + i) % p == (l.val / p * ((p * p + p + i) / p) + l.val % p) % p
              else if p * p + p + i < p * p + p then p * p + p + i - p * p == l.val / p else false) then 1 else 0)) = 0 := by
      have hge : ¬ (p * p + p < p * p) := by omega
      simp [sumList, hge]
    rw [h1, h2, h3]
  · by_cases hlv : l.val < p * p + p
    · simp only [hl, hlv, ↓reduceIte]
      have h1 :
          countRange (p * p) (fun t =>
            if t < p * p then (t / p == l.val - p * p)
            else if t < p * p + p then false else true) = p := by
        unfold countRange
        rw [sumList_map_eq _ (fun t => if t / p == l.val - p * p then 1 else 0)
          (List.range (p * p)) (fun t ht => by simp [List.mem_range.mp ht])]
        exact countRange_vert_line p (l.val - p * p) hp (by omega)
      have h2 :
          sumList ((List.range p).map (fun i =>
            if (if p * p + i < p * p then (p * p + i) / p == l.val - p * p
                else if p * p + i < p * p + p then false else true) then 1 else 0)) = 0 := by
        rw [sumList_map_eq _ (fun _ => 0) (List.range p)
          (fun i hi => by
            have hilt : i < p := List.mem_range.mp hi
            have hge : ¬ (p * p + i < p * p) := by omega
            have hlt2 : p * p + i < p * p + p := by omega
            simp [hge, hlt2])]
        rw [sumList_map_const, Nat.mul_zero]
      have h3 :
          sumList ((List.range 1).map (fun i =>
            if (if p * p + p + i < p * p then (p * p + p + i) / p == l.val - p * p
                else if p * p + p + i < p * p + p then false else true) then 1 else 0)) = 1 := by
        have hge : ¬ (p * p + p < p * p) := by omega
        simp [sumList, hge]
      rw [h1, h2, h3]
    · simp only [hl, hlv, ↓reduceIte]
      have h1 : countRange (p * p) (fun t => if t < p * p then false else true) = 0 := by
        unfold countRange
        rw [sumList_map_eq _ (fun _ => 0) (List.range (p * p))
          (fun t ht => by simp [List.mem_range.mp ht])]
        rw [sumList_map_const, Nat.mul_zero]
      have h2 :
          sumList ((List.range p).map (fun i =>
            if (if p * p + i < p * p then false else true) then 1 else 0)) = p := by
        rw [sumList_map_eq _ (fun _ => 1) (List.range p)
          (fun i _ => by
            have hge : ¬ (p * p + i < p * p) := by omega
            simp [hge])]
        rw [sumList_map_const, List.length_range, Nat.mul_one]
      have h3 :
          sumList ((List.range 1).map (fun i =>
            if (if p * p + p + i < p * p then false else true) then 1 else 0)) = 1 := by
        simp [sumList]
      rw [h1, h2, h3]
      omega

/-- Exact total number of `1`s in `PG(2, p)`: `(p + 1) * (p^2 + p + 1)`. -/
theorem pg2_ones_eq (p : Nat) (hp : 0 < p) :
    totalOnes (pg2Inc p) = (p + 1) * (p * p + p + 1) := by
  unfold totalOnes
  rw [sumList_map_eq _ (fun _ => p + 1) (finList (p * p + p + 1))
    (fun l _ => pg2_row_deg_eq p hp l)]
  rw [sumList_map_const, length_finList, Nat.mul_comm]

/-! ## Section 5: Main Exact Infinite-Family Theorem -/

/-- Exact Zarankiewicz number for ALL primes `p : Nat`:
    `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)`. -/
theorem zarankiewicz_k22_prime_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p + 1) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p + 1)) ∧
    (∀ M : Fin (p * p + p + 1) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M -> totalOnes M <= (p + 1) * (p * p + p + 1)) := by
  have hpos : 0 < p := by have := hp.1; omega
  exact ⟨⟨pg2Inc p, pg2_prime_is_k22_free p hp, pg2_ones_eq p hpos⟩,
         reiman_projective_upper_bound p⟩

/-- Exact KST equality for `PG(2, p)`: the universal upper bound is tight. -/
theorem pg2_kst_tight (p : Nat) (hp : 0 < p) :
    let n := p * p + p + 1
    let e := totalOnes (pg2Inc p)
    e * (e - n) = n * (n * (n - 1)) := by
  intro n e
  have he : e = (p + 1) * n := pg2_ones_eq p hp
  rw [he]
  have hsub : (p + 1) * n - n = p * n := by
    rw [Nat.succ_mul]
    omega
  rw [hsub]
  have hn1 : n - 1 = p * p + p := by omega
  rw [hn1]
  have h1 : (p + 1) * p = p * p + p := by rw [Nat.add_mul, Nat.one_mul]
  calc (p + 1) * n * (p * n)
      = ((p + 1) * p) * (n * n) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ = (p * p + p) * (n * n) := by rw [h1]
    _ = n * (n * (p * p + p)) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]

/-! ## Section 6: One size below the projective plane

Write n = q(q+1). A matrix with more than (q+1)n - q ones would have
row and column excesses each less than q (`excess_lt`). Adding
`excess_balance` for both orientations forces their sum to be
at least 2(q+1). For prime q we reach the bound by deleting an incident
line and point from the projective plane.
-/

/-- Number of ones in column `j` among rows in `S`. -/
def degOn {m n : Nat} (M : Fin m -> Fin n -> Bool) (S : List (Fin m)) (j : Fin n) : Nat :=
  countBool (fun i => M i j) S

/-- Count pairs of rows sharing a column. Off the diagonal each pair contributes at most one. -/
theorem degOn_pair_bound {m n : Nat} (M : Fin m -> Fin n -> Bool) (h : IsK22Free M)
    (S T : List (Fin m)) (ht : T.Nodup) (hsub : ∀ i ∈ S, i ∈ T) :
    sumList ((finList n).map (fun j => degOn M S j * degOn M T j)) + S.length ≤
      S.length * T.length + sumList (S.map (rowDeg M)) := by
  have hcons (i : Fin m) (U : List (Fin m)) (j : Fin n) :
      degOn M (i :: U) j = (if M i j then 1 else 0) + degOn M U j := rfl
  have hpair (i k : Fin m) (hne : i ≠ k) :
      sumList ((finList n).map (fun j =>
        (if M i j then 1 else 0) * (if M k j then 1 else 0))) ≤ 1 := by
    have heq (j : Fin n) : (if M i j then 1 else 0) * (if M k j then 1 else 0) =
        if M i j && M k j then 1 else 0 := by
      cases M i j <;> cases M k j <;> rfl
    simp only [heq]
    apply countBool_le_one_of_unique (fun j => M i j && M k j) _ (List.nodup_finRange n)
    intro j l _ _ hj hl
    obtain ⟨hij, hkj⟩ := (Bool.and_eq_true _ _).mp hj
    obtain ⟨hil, hkl⟩ := (Bool.and_eq_true _ _).mp hl
    by_cases hjl : j = l
    · exact hjl
    · exact False.elim (Bool.noConfusion ((h i k j l hne hjl hij hil hkj).symm.trans hkl))
  have hrow (i : Fin m) (U : List (Fin m)) (hu : U.Nodup) :
      sumList ((finList n).map (fun j => (if M i j then 1 else 0) * degOn M U j)) +
        (if i ∈ U then 1 else 0) ≤ U.length + (if i ∈ U then rowDeg M i else 0) := by
    induction U with
    | nil => simp [degOn, countBool, sumList, sumList_map_const]
    | cons k U ih =>
      obtain ⟨hk, hd⟩ := List.nodup_cons.mp hu
      specialize ih hd
      simp only [hcons, Nat.mul_add, sumList_map_add, List.length_cons, List.mem_cons]
      by_cases he : i = k
      · subst k
        have heq (j : Fin n) : (if M i j then 1 else 0) * (if M i j then 1 else 0) =
            (if M i j then 1 else 0) := by cases M i j <;> rfl
        simp only [hk, heq, true_or, ↓reduceIte, Nat.add_zero, rowDeg, countBool] at ih ⊢
        omega
      · simp only [he, false_or]
        have := hpair i k he
        omega
  induction S with
  | nil => simp [degOn, countBool, sumList, sumList_map_const]
  | cons i S ih =>
    have hi := hsub i (by simp)
    have hr := hrow i T ht
    simp only [hi, ↓reduceIte] at hr
    specialize ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk))
    simp only [hcons, Nat.add_mul, sumList_map_add, List.length_cons, Nat.succ_mul,
      List.map_cons, sumList]
    omega

private theorem sumList_map_scale {α : Type} (a : Nat) (f : α -> Nat) (xs : List α) :
    sumList (xs.map (fun x => a * f x)) = a * sumList (xs.map f) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.map_cons, sumList, ih, Nat.mul_add]

private theorem degOn_sum {m n : Nat} (M : Fin m -> Fin n -> Bool) (S : List (Fin m)) :
    sumList ((finList n).map (degOn M S)) = sumList (S.map (rowDeg M)) := by
  induction S with
  | nil =>
    change sumList ((finList n).map (fun _ => 0)) = 0
    rw [sumList_map_const, Nat.mul_zero]
  | cons i S ih =>
    change sumList ((finList n).map (fun j => (if M i j then 1 else 0) + degOn M S j)) =
      rowDeg M i + sumList (S.map (rowDeg M))
    rw [sumList_map_add, ih]
    rfl

private theorem degOn_le {m n : Nat} (M : Fin m -> Fin n -> Bool) (j : Fin n)
    {S T : List (Fin m)} (hs : S.Sublist T) : degOn M S j ≤ degOn M T j := by
  induction hs with
  | slnil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons i _ ih => exact Nat.add_le_add_left ih _

/-- Sum of the amounts by which individual row degrees exceed the target q + 1. -/
def rowExcess {m n : Nat} (M : Fin m -> Fin n -> Bool) (q : Nat) : Nat :=
  sumList ((finList m).map (fun i => rowDeg M i - (q + 1)))

/-- Discrete convexity between consecutive integers a and a + 1. -/
private theorem discrete_square (a x : Nat) : (2 * a + 1) * x ≤ x * x + a * (a + 1) := by
  rcases Nat.le_total x a with hx | hx
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
    have : x * x + (x + d) * (x + d + 1) = (2 * (x + d) + 1) * x + d * d + d := by grind
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
    have : (a + d) * (a + d) + a * (a + 1) + d = (2 * a + 1) * (a + d) + d * d := by grind
    have := Nat.le_mul_self d
    omega

/-- Suppose the matrix exceeds the proposed bound. Every set of at most q rows
    has fewer than q extra ones above its combined target. For column j, let
    d j count all its ones and b j count those in S. Apply discrete convexity to
    d j + b j, bounding the three terms of its square by row pair counts. -/
private theorem small_set_bound {q n : Nat} (hn : n = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) (he : (q + 1) * n < totalOnes M + q)
    (S : List (Fin n)) (hs : S.Nodup) (hk : S.length ≤ q) :
    sumList (S.map (rowDeg M)) < (q + 1) * S.length + q := by
  let T := finList n
  let d := degOn M T
  let b := degOn M S
  have ht : T.Nodup := List.nodup_finRange n
  -- Bound the sums of d², b² and b·d, respectively.
  have hA := degOn_pair_bound M h T T ht (fun _ hi => hi)
  have hB := degOn_pair_bound M h S S hs (fun _ hi => hi)
  have hC := degOn_pair_bound M h S T ht (fun i _ => mem_finList i)
  have hsq (j : Fin n) : (2 * (q + 1) + 1) * (d j + b j) ≤
      d j * d j + b j * b j + 2 * (b j * d j) + (q + 1) * (q + 2) := by
    have hx := discrete_square (q + 1) (d j + b j)
    rw [show (d j + b j) * (d j + b j) = d j * d j + b j * b j + 2 * (b j * d j) by grind] at hx
    exact hx
  have hu := sumList_map_le _ _ (finList n) (fun j _ => hsq j)
  simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
    d, b, T, degOn_sum] at hu
  simp only [T, length_finList] at hA hC
  change (q + 1) * n < sumList ((finList n).map (rowDeg M)) + q at he
  apply Nat.lt_of_not_ge
  intro hr
  have he' := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt he)
  have hr' := Nat.mul_le_mul_left q hr
  have hk' := Nat.mul_self_le_mul_self hk
  -- With n = q(q + 1), the terms in n² and in |S|·n cancel.
  have h1 : n * n + n * ((q + 1) * (q + 2)) = 2 * ((q + 1) * ((q + 1) * n)) := by rw [hn]; grind
  have h2 : S.length * n = q * ((q + 1) * S.length) := by grind
  rw [Nat.succ_mul (2 * (q + 1)), Nat.mul_assoc 2, Nat.mul_add (q + 1),
    Nat.succ_mul q (sumList (S.map (rowDeg M)))] at hu
  rw [Nat.mul_succ, Nat.mul_add (q + 1) _ q, Nat.succ_mul q q] at he'
  rw [Nat.mul_add] at hr'
  omega

/-- Both cutoffs q + 1 and q + 2 retain every positive contribution to the excess. -/
private theorem filter_excess {α : Type} (f : α -> Nat) (xs : List α) {q t : Nat}
    (hlo : q + 1 ≤ t) (hhi : t ≤ q + 2) :
    let S := xs.filter (fun i => decide (t ≤ f i))
    sumList (S.map f) = (q + 1) * S.length + sumList (xs.map (fun i => f i - (q + 1))) := by
  induction xs with
  | nil => simp [sumList]
  | cons i xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq, List.map_cons, sumList]
    split
    · simp only [List.map_cons, sumList, List.length_cons, Nat.mul_succ]
      omega
    · omega

/-- If more than q rows exceed the target, take q of them to contradict
    the small set bound. Otherwise apply that bound to all of them at once. -/
private theorem excess_lt {q n : Nat} (hn : n = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) (he : (q + 1) * n < totalOnes M + q) :
    rowExcess M q < q := by
  let S := (finList n).filter (fun i => decide (q + 2 ≤ rowDeg M i))
  have hs : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hk : S.length ≤ q := by
    apply Nat.le_of_not_gt
    intro hgt
    have htake := small_set_bound hn M h he (S.take q)
      ((List.take_sublist q S).nodup hs) (by rw [List.length_take]; omega)
    have hlo := sumList_map_le (fun _ => q + 2) (rowDeg M) (S.take q) (fun i hi =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi : i ∈ S)).2)
    rw [sumList_map_const, Nat.mul_comm, Nat.succ_mul (q + 1)] at hlo
    rw [List.length_take_of_le (Nat.le_of_lt hgt)] at hlo htake
    omega
  have hg := small_set_bound hn M h he S hs hk
  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
    filter_excess (rowDeg M) (finList n) (Nat.le_succ (q + 1)) (Nat.le_refl _)
  omega

private theorem count_high_rows {α : Type} (f : α -> Nat) (xs : List α) (q : Nat) :
    sumList (xs.map f) ≤ q * xs.length + (xs.filter (fun i => decide (q + 1 ≤ f i))).length +
      sumList (xs.map (fun i => f i - (q + 1))) := by
  induction xs with
  | nil => simp [sumList]
  | cons i xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq, List.map_cons, sumList,
      List.length_cons, Nat.mul_succ]
    split
    · rw [List.length_cons]; omega
    · omega

/-- With b selected ones among d ones in a column, the selected ones can
    use at most q times that column's shortfall below q + 1. -/
private theorem column_charge (q d b : Nat) (h : b ≤ d) :
    (q + 1) * b + q * d ≤ b * d + q * (q + 1) + q * (d - (q + 1)) := by
  by_cases hd : d ≤ q
  · have hx := Nat.mul_le_mul_right (q + 1 - d) (Nat.le_trans h hd)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b (q + 1)] at hx
    have := Nat.mul_le_mul_left q (show d ≤ q + 1 by omega)
    omega
  · have hx := Nat.mul_le_mul_right b (show q + 1 ≤ d by omega)
    rw [Nat.mul_comm d b] at hx
    rw [Nat.mul_sub]
    omega

/-- Select every row of degree at least q + 1. Their excess has to be
    supported by the columns below target, since two rows meet at most once. -/
private theorem excess_balance {q n : Nat} (hn : n = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M) :
    (q + 1) * totalOnes M + n + q * rowExcess M q ≤
      (q + 1) * ((q + 1) * n) + q * rowExcess (transpose M) q + rowExcess M q := by
  let S := (finList n).filter (fun i => decide (q + 1 ≤ rowDeg M i))
  have hs : S.Sublist (finList n) := List.filter_sublist
  have hp := degOn_pair_bound M h S (finList n) (List.nodup_finRange n)
    (fun i _ => mem_finList i)
  rw [length_finList] at hp
  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
    filter_excess (rowDeg M) (finList n) (Nat.le_refl _) (Nat.le_succ _)
  have hc : totalOnes M ≤ q * n + S.length + rowExcess M q := by
    have := count_high_rows (rowDeg M) (finList n) q
    rw [length_finList] at this
    exact this
  have hu := sumList_map_le _ _ (finList n) (fun j _ =>
    column_charge q _ _ (degOn_le M j hs))
  simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
    degOn_sum] at hu
  change (q + 1) * sumList (S.map (rowDeg M)) + q * totalOnes M ≤
    _ + q * rowExcess (transpose M) q at hu
  have h1 : n * (q * (q + 1)) + q * n + n = (q + 1) * ((q + 1) * n) := by grind
  have h2 : S.length * n = q * ((q + 1) * S.length) := by grind
  rw [Nat.succ_mul, hsum, Nat.mul_add q] at hu
  rw [Nat.succ_mul q (totalOnes M)]
  omega

/-- Upper bound one size below the projective-plane order, attained for prime q. -/
theorem truncated_projective_upper_bound (q : Nat)
    (M : Fin (q * q + q) -> Fin (q * q + q) -> Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * (q * q + q) - q := by
  let n := q * q + q
  have hn : n = q * q + q := rfl
  suffices totalOnes M + q ≤ (q + 1) * n by exact Nat.le_sub_of_add_le this
  apply Nat.le_of_not_gt
  intro he
  have ht := transpose_isK22Free M h
  have het : (q + 1) * n < totalOnes (transpose M) + q := by
    rw [totalOnes_transpose]
    exact he
  have hr := excess_lt hn M h he
  have hc := excess_lt hn (transpose M) ht het
  -- The mixed terms cancel when the two orientations are added.
  have hrow := excess_balance hn M h
  have hcol := excess_balance hn (transpose M) ht
  rw [totalOnes_transpose, show transpose (transpose M) = M from rfl] at hcol
  have hx := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ, Nat.mul_add (q + 1) (totalOnes M), Nat.succ_mul q q] at hx
  omega

/-- Delete the line at infinity and its point incident with the vertical lines. -/
def pg2Trunc (p : Nat) (l t : Fin (p * p + p)) : Bool :=
  pg2Inc p l.castSucc t.castSucc

theorem pg2Trunc_isK22Free (p : Nat) (hp : IsPrimeNat p) :
    IsK22Free (pg2Trunc p) := by
  intro i k j l hik hjl
  exact pg2_prime_is_k22_free p hp i.castSucc k.castSucc j.castSucc l.castSucc
    (fun h => hik (Fin.castSucc_inj.mp h))
    (fun h => hjl (Fin.castSucc_inj.mp h))

/-- Among the surviving lines, exactly the `p` vertical lines lose one incidence. -/
theorem pg2Trunc_ones_eq (p : Nat) (hp : 0 < p) :
    totalOnes (pg2Trunc p) = (p + 1) * (p * p + p) - p := by
  let lost := fun l : Fin (p * p + p) => if p * p ≤ l.val then 1 else 0
  have hrow (l : Fin (p * p + p)) : rowDeg (pg2Trunc p) l + lost l = p + 1 := by
    have hlast : pg2Inc p l.castSucc (Fin.last (p * p + p)) =
        !(decide (l.val < p * p)) := by
      have hge : ¬ p * p + p < p * p := by omega
      simp [pg2Inc, hge, l.isLt]
    have h := pg2_row_deg_eq p hp l.castSucc
    simp only [rowDeg, countBool, finList, List.finRange_succ_last, List.map_append,
      List.map_map, List.map_singleton, sumList_append, sumList, Nat.add_zero, hlast] at h
    by_cases hl : l.val < p * p <;> simpa [lost, hl, rowDeg, countBool, pg2Trunc, finList,
      Function.comp_def, ← Nat.not_lt] using! h
  have hlost : sumList ((finList (p * p + p)).map lost) = p := by
    have hc := countBool_finList_eq_countRange (p * p + p) (fun t => !(decide (t < p * p)))
    rw [countRange_add] at hc
    have hzero : countRange (p * p) (fun t => !(decide (t < p * p))) = 0 := by
      apply countBool_eq_zero_of_all_false
      intro t ht
      simp [List.mem_range.mp ht]
    rw [hzero, Nat.zero_add] at hc
    simp [countBool, Nat.not_lt, sumList_map_const, List.length_range,
      lost] at hc ⊢
    exact hc
  have h := sumList_map_eq _ (fun _ => p + 1) (finList (p * p + p)) (fun i _ => hrow i)
  rw [sumList_map_add, hlost, sumList_map_const, length_finList, Nat.mul_comm (p * p + p) (p + 1)] at h
  rw [← h, Nat.add_sub_cancel]
  rfl

/-- Exact value one size below the projective plane for every prime p.
    z(p²+p, p²+p; 2, 2) = (p + 1)(p²+p) - p. -/
theorem zarankiewicz_k22_prime_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p) - p) ∧
    (∀ M : Fin (p * p + p) -> Fin (p * p + p) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p) - p) := by
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  exact ⟨⟨pg2Trunc p, pg2Trunc_isK22Free p hp, pg2Trunc_ones_eq p hpos⟩,
         truncated_projective_upper_bound p⟩

/-! ## Section 7: Deleting lines while keeping all points

At the full projective column count, deleting s rows gives a slack of
s(s - 1) in the discrete pair bound. One additional incidence costs 2q.
-/

/-- A linear bound with an arbitrary natural parameter q. Count ordered
    pairs of rows by column and use the consecutive integers q and q + 1. -/
theorem k22_discrete_column_bound {m n : Nat} (q : Nat)
    (M : Fin m -> Fin n -> Bool) (h : IsK22Free M) :
    2 * q * totalOnes M + m ≤ m * m + n * (q * (q + 1)) := by
  have hp := degOn_pair_bound M h (finList m) (finList m) (List.nodup_finRange m)
    (fun _ hi => hi)
  have hu := sumList_map_le _ _ (finList n)
    (fun j _ => discrete_square q (degOn M (finList m) j))
  rw [length_finList] at hp
  rw [sumList_map_scale, degOn_sum, Nat.succ_mul, sumList_map_add,
    sumList_map_const, length_finList] at hu
  change 2 * q * sumList ((finList m).map (rowDeg M)) + m ≤ _
  omega

/-- A bound for every number of deleted lines s and every natural order q. -/
theorem asymmetric_projective_bound (q m s : Nat) (hs : m + s = q * q + q + 1)
    (M : Fin m -> Fin (q * q + q + 1) -> Bool) (h : IsK22Free M) :
    2 * q * totalOnes M ≤ 2 * q * ((q + 1) * m) + s * (s - 1) := by
  have hu := k22_discrete_column_bound q M h
  have hid : m * m + (q * q + q + 1) * (q * (q + 1)) + s =
      2 * q * ((q + 1) * m) + s * s + m := by
    rw [← hs]
    have hx : q * (q + 1) + 1 = m + s := by rw [Nat.mul_succ, hs]
    calc
      _ = m * (q * (q + 1)) + m * m + s * (q * (q + 1) + 1) := by grind
      _ = m * (q * (q + 1)) + m * (q * (q + 1) + 1) + s * s := by rw [hx]; grind
      _ = _ := by grind
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Deleting s lines preserves optimality of the remaining rows whenever
    s(s - 1) < 2q. The upper bound needs no primality hypothesis. -/
theorem asymmetric_projective_upper_bound (q m s : Nat) (hs : m + s = q * q + q + 1)
    (hsmall : s * (s - 1) < 2 * q)
    (M : Fin m -> Fin (q * q + q + 1) -> Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * m := by
  have hu := asymmetric_projective_bound q m s hs M h
  apply Nat.le_of_not_gt
  intro he
  have hmul := Nat.mul_le_mul_left (2 * q) (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at hmul
  omega

/-- For every prime p, keep the first m lines of PG(2, p) and all points.
    If the number s of deleted lines satisfies s(s - 1) < 2p, this is optimal. -/
theorem zarankiewicz_k22_prime_line_deletions_exact (p : Nat) (hp : IsPrimeNat p)
    (m s : Nat) (hs : m + s = p * p + p + 1) (hsmall : s * (s - 1) < 2 * p) :
    (∃ M : Fin m -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * m) ∧
    (∀ M : Fin m -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * m) := by
  let inc : Fin m -> Fin (p * p + p + 1) := fun i => ⟨i.val, by omega⟩
  let M := fun i => pg2Inc p (inc i)
  refine ⟨⟨M, ?_, ?_⟩, asymmetric_projective_upper_bound p m s hs hsmall⟩
  · intro i k j l hik hjl
    exact pg2_prime_is_k22_free p hp (inc i) (inc k) j l
      (fun eq => hik (Fin.ext (congrArg (@Fin.val (p * p + p + 1)) eq))) hjl
  · have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    unfold totalOnes
    rw [sumList_map_eq (fun i => rowDeg M i) (fun _ => p + 1) (finList m)
      (fun i _ => pg2_row_deg_eq p hpos (inc i))]
    rw [sumList_map_const, length_finList, Nat.mul_comm]

/-- Exact asymmetric value after deleting just one line of PG(2, p). -/
theorem zarankiewicz_k22_prime_asymmetric_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p)) ∧
    (∀ M : Fin (p * p + p) -> Fin (p * p + p + 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p)) := by
  exact zarankiewicz_k22_prime_line_deletions_exact p hp (p * p + p) 1 rfl
    (by have := hp.1; omega)

/-! ## Section 8: Two sizes below the projective plane

Let n = q² + q - 1. Assume a matrix exceeds the claimed bound.
First control its row excess E by counting pairs with a set of rows
counted twice. Next select the rows of degree at least q+1. Counting
their intersections with all rows and with each other forces the
column excess to be strictly larger than E. Transposition gives
the reverse inequality. For prime q, a second deletion from pg2Trunc
gives equality.
-/

/-- For any set S of k rows with at least X ones beyond the target, apply
    discrete convexity at a + 1 to the column degrees counted with S doubled. -/
private theorem double_set_bound {q n : Nat} (hn : n + 1 = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q)
    (S : List (Fin n)) (hs : S.Nodup) (X : Nat)
    (hx : (q + 1) * S.length + X ≤ sumList (S.map (rowDeg M))) (a : Nat) :
    2 * (a + 1) * ((q + 1) * n + 2) + 2 * a * ((q + 1) * S.length + X) +
        2 * n + 5 * S.length ≤
      n * (q * q + q) + S.length * S.length + 2 * (S.length * (q * q + q)) +
        n * ((a + 1) * (a + 2)) + 2 * (a + 1) * (2 * q) := by
  let T := finList n
  let d := degOn M T
  let b := degOn M S
  have ht : T.Nodup := List.nodup_finRange n
  have hA := degOn_pair_bound M h T T ht (fun _ hi => hi)
  have hB := degOn_pair_bound M h S S hs (fun _ hi => hi)
  have hC := degOn_pair_bound M h S T ht (fun i _ => mem_finList i)
  have hsq (j : Fin n) : (2 * (a + 1) + 1) * (d j + b j) ≤
      d j * d j + b j * b j + 2 * (b j * d j) + (a + 1) * (a + 2) := by
    have hh := discrete_square (a + 1) (d j + b j)
    rw [show (d j + b j) * (d j + b j) = d j * d j + b j * b j + 2 * (b j * d j) by grind] at hh
    exact hh
  have hu := sumList_map_le _ _ (finList n) (fun j _ => hsq j)
  simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
    d, b, T, degOn_sum] at hu
  simp only [T, length_finList] at hA hC
  change (q + 1) * n + 2 ≤ sumList ((finList n).map (rowDeg M)) + 2 * q at he
  have he' := Nat.mul_le_mul_left (2 * (a + 1)) he
  have hx' := Nat.mul_le_mul_left (2 * a) hx
  rw [Nat.succ_mul, Nat.mul_add (2 * (a + 1)), Nat.mul_succ 2 a, Nat.add_mul,
    Nat.add_mul] at hu
  rw [Nat.mul_add (2 * (a + 1)) _ (2 * q), Nat.mul_succ 2 a, Nat.add_mul,
    Nat.add_mul, Nat.add_mul] at he'
  rw [← hn, Nat.mul_succ n, Nat.mul_succ S.length, Nat.mul_succ 2 a, Nat.add_mul,
    Nat.add_mul]
  omega

private theorem double_set_numeric {q n : Nat} (hn : n + 1 = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q)
    (S : List (Fin n)) (hs : S.Nodup) (X : Nat)
    (hx : (q + 1) * S.length + X ≤ sumList (S.map (rowDeg M))) :
    2 * q * X + 5 * S.length + 2 + 2 * q ≤ 2 * (q * q) + S.length * S.length ∧
    2 * (q + 1) * X + (2 * q + 7) * S.length + 8 ≤
      4 * (q * q) + 4 * q + S.length * S.length := by
  constructor
  · have := double_set_bound hn M h he S hs X hx q
    grind
  · have := double_set_bound hn M h he S hs X hx (q + 1)
    grind

/-- At k equal to the number of rows strictly above target, convexity
    at q + 1 and q + 2 yields two simultaneous bounds for the excess. -/
private theorem double_excess_numeric {q n : Nat} (hn : n + 1 = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q) :
    ∃ k : Nat, k ≤ rowExcess M q ∧
      2 * q * rowExcess M q + 5 * k + 2 + 2 * q ≤ 2 * (q * q) + k * k ∧
      2 * (q + 1) * rowExcess M q + (2 * q + 7) * k + 8 ≤ 4 * (q * q) + 4 * q + k * k := by
  let S := (finList n).filter (fun i => decide (q + 2 ≤ rowDeg M i))
  have hs : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
    filter_excess (rowDeg M) (finList n) (Nat.le_succ (q + 1)) (Nat.le_refl _)
  refine ⟨S.length, ?_, double_set_numeric hn M h he S hs _ (Nat.le_of_eq hsum.symm)⟩
  have hlo := sumList_map_le (fun _ => q + 2) (rowDeg M) S (fun i hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [sumList_map_const, Nat.mul_comm, Nat.succ_mul (q + 1)] at hlo
  omega

/-- If more than 2q rows exceed the target, taking the first 2q contradicts
    the cutoff. Apply the cutoff to all rows above target, including equality in the size bound. -/
private theorem double_excess_lt {q n : Nat} (hn : n + 1 = q * q + q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q) :
    rowExcess M q < 2 * q := by
  have hcut (S : List (Fin n)) (hs : S.Nodup) (hk : S.length ≤ 2 * q) :
      sumList (S.map (rowDeg M)) < (q + 1) * S.length + 2 * q := by
    apply Nat.lt_of_not_ge
    intro hx
    have hu := (double_set_numeric hn M h he S hs (2 * q) hx).2
    have := Nat.mul_le_mul_right S.length (show S.length ≤ 2 * q + 7 by omega)
    have hid : 2 * (q + 1) * (2 * q) = 4 * (q * q) + 4 * q := by grind
    omega
  let S := (finList n).filter (fun i => decide (q + 2 ≤ rowDeg M i))
  have hs : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hk : S.length ≤ 2 * q := by
    apply Nat.le_of_not_gt
    intro hgt
    have htake := hcut (S.take (2 * q))
      ((List.take_sublist (2 * q) S).nodup hs) (by rw [List.length_take]; omega)
    have hlo := sumList_map_le (fun _ => q + 2) (rowDeg M) (S.take (2 * q)) (fun i hi =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hi : i ∈ S)).2)
    rw [sumList_map_const, Nat.mul_comm, Nat.succ_mul (q + 1)] at hlo
    rw [List.length_take_of_le (Nat.le_of_lt hgt)] at hlo htake
    omega
  have hg := hcut S hs hk
  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + rowExcess M q :=
    filter_excess (rowDeg M) (finList n) (Nat.le_succ (q + 1)) (Nat.le_refl _)
  omega

/-- Counting the intersections of a single column with all columns bounds
    its degree in terms of the total row shortfall. -/
private theorem double_degree_cap {q n : Nat} (hn : n + 1 = q * q + q)
    (M : Fin n → Fin n → Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q)
    (hex : rowExcess M q < 2 * q) (j : Fin n) :
    colDeg M j - (q + 1) ≤ 3 := by
  let A := transpose M
  let b := degOn A [j]
  let d := degOn A (finList n)
  have hp := degOn_pair_bound A (transpose_isK22Free M h) [j] (finList n)
    (List.nodup_finRange n) (fun i _ => mem_finList i)
  simp only [List.length_cons, List.length_nil, length_finList, Nat.zero_add, Nat.one_mul,
    List.map_singleton, sumList, Nat.add_zero] at hp
  change sumList ((finList n).map (fun i => b i * d i)) + 1 ≤ n + colDeg M j at hp
  have hb : sumList ((finList n).map b) = colDeg M j := by
    unfold b
    rw [degOn_sum]
    exact Nat.add_zero _
  have hu (i : Fin n) :
      (q + 1) * b i + d i ≤ b i * d i + (q + 1) + (d i - (q + 1)) := by
    have hi : b i = if M i j then 1 else 0 := Nat.add_zero _
    rw [hi]
    split <;> simp only [Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul] <;> omega
  have hx := sumList_map_le _ _ (finList n) (fun i _ => hu i)
  rw [sumList_map_add, sumList_map_scale, hb, sumList_map_add, sumList_map_add,
    sumList_map_const, length_finList] at hx
  change (q + 1) * colDeg M j + totalOnes M ≤
    sumList ((finList n).map (fun i => b i * d i)) + n * (q + 1) + rowExcess M q at hx
  rw [Nat.succ_mul, Nat.mul_comm n] at hx
  apply Nat.le_of_not_gt
  intro hg
  have hm := Nat.mul_le_mul_left q (show q + 5 ≤ colDeg M j by omega)
  rw [Nat.mul_add, Nat.mul_comm q 5] at hm
  omega

/-- First prove the conclusion from E < 2q for q ≥ 10. Otherwise kernel
    decide proves ha → hb → conclusion for 2 ≤ q ≤ 9, E < 2q and k ≤ E. -/
private theorem double_numeric (q E k : Nat) (hq : 2 ≤ q) (hE : E < 2 * q) (hk : k ≤ E)
    (ha : 2 * q * E + 5 * k + 2 + 2 * q ≤ 2 * (q * q) + k * k)
    (hb : 2 * (q + 1) * E + (2 * q + 7) * k + 8 ≤ 4 * (q * q) + 4 * q + k * k) :
    3 * (E * E) + 4 * ((q - 1) * E) <
      3 * E + (q - 1) * (q * E) + 4 * (q - 1) := by
  by_cases h : 10 ≤ q
  · have h₁ := Nat.mul_le_mul_right E (show E + 1 ≤ 2 * q by omega)
    have h₂ := Nat.mul_le_mul_right ((q - 1) * E) h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h₁
    rw [Nat.mul_left_comm q] at h₂
    have h₃ : (q - 1) * E + E = q * E := by
      rw [← Nat.succ_mul, show (q - 1).succ = q by omega]
    omega
  · have small :
        ∀ i : Fin 8, let r := i.val + 2
        ∀ e : Fin (2 * r), ∀ j : Fin (e.val + 1),
        2 * r * e.val + 5 * j.val + 2 + 2 * r ≤ 2 * (r * r) + j.val * j.val →
        2 * (r + 1) * e.val + (2 * r + 7) * j.val + 8 ≤ 4 * (r * r) + 4 * r + j.val * j.val →
        3 * (e.val * e.val) + 4 * ((r - 1) * e.val) <
          3 * e.val + (r - 1) * (r * e.val) + 4 * (r - 1) := by decide
    have aux := small ⟨q - 2, by omega⟩
    dsimp only at aux
    rw [Nat.sub_add_cancel hq] at aux
    exact aux ⟨E, hE⟩ ⟨k, Nat.lt_succ_of_le hk⟩ ha hb

/-- A column of excess f ≤ 3 meets the selected rows b times. The term
    b * f and the gap in discrete convexity together bound its excess. -/
private theorem excess_gap (q t b f : Nat) (ht : t + 1 = q) (hf : f ≤ 3) :
    t * (q * f) + 3 * ((2 * t + 1) * b) ≤
      2 * t * (b * f) + 3 * (b * b + t * q) := by
  have ha := discrete_square t b
  rw [ht] at ha
  have hb := Nat.le_mul_self b
  have hc := Nat.mul_le_mul_left f (show t * q + (2 * t + 1) * b ≤
      2 * t * b + (b * b + t * q) by rw [Nat.add_mul, Nat.one_mul]; omega)
  have he := Nat.mul_le_mul_left (3 - f) ha
  rw [Nat.sub_mul, Nat.sub_mul] at he
  have he₁ := Nat.mul_le_mul_right ((2 * t + 1) * b) hf
  have he₂ := Nat.mul_le_mul_right (b * b + t * q) hf
  rw [Nat.mul_add, Nat.mul_add f (2 * t * b), Nat.mul_comm f (t * q),
    Nat.mul_assoc t, Nat.mul_comm f (2 * t * b), Nat.mul_assoc (2 * t)] at hc
  omega

/-- For h selected rows carrying (q + 1)h + E incidences, the pair bound
    leaves at most E(E - 1) slack at the two consecutive values q - 1 and q. -/
private theorem double_square_slack (q t n h E : Nat)
    (ht : t + 1 = q) (hq : 2 ≤ q) (hn : n + 1 = q * q + q)
    (hh : h ≤ n) (hl : n + 2 ≤ h + 2 * q + E) :
    h * h + n * (t * q) + E ≤ 2 * t * ((q + 1) * h + E) + h + E * E := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  have h₁ : k ≤ 2 * t + E := by omega
  have h₂ := Nat.mul_le_mul_right k h₁
  have h₃ : E * k + E ≤ k + 2 * t * E + E * E := by
    rcases Nat.le_total E k with hle | hle
    · have := Nat.mul_le_mul_right E h₁
      rw [Nat.add_mul, Nat.mul_comm k E] at this
      omega
    · have := Nat.mul_le_mul_left E hle
      have hm := Nat.mul_le_mul_right E (show 1 ≤ 2 * t by omega)
      rw [Nat.one_mul] at hm
      omega
  rw [Nat.add_mul] at h₂
  have h₄ : k * k + E ≤ (2 * t + 1) * k + 2 * t * E + E * E := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h₅ : h * h + n * (t * q) + (2 * t + 1) * k =
      2 * t * ((q + 1) * h) + h + k * k := by
    subst q
    have hn' : n = t * t + 3 * t + 1 := by grind
    have hh' : h + k = t * t + 3 * t + 1 := by omega
    grind
  rw [Nat.mul_add (2 * t) _ E]
  omega

/-- Refine column_charge by retaining the contribution from columns
    that exceed the target on the left. -/
private theorem column_charge_strong (q d b : Nat) (h : b ≤ d) :
    (q + 1) * b + q * d + b * (d - (q + 1)) ≤
      b * d + q * (q + 1) + q * (d - (q + 1)) := by
  rcases Nat.le_total d (q + 1) with hd | hd
  · have := column_charge q d b h
    rw [Nat.sub_eq_zero_of_le hd, Nat.mul_zero] at this ⊢
    omega
  · have hx := Nat.sub_add_cancel hd
    have h₁ := congrArg (fun x => b * x) hx
    have h₂ := congrArg (fun x => q * x) hx
    rw [Nat.mul_add, Nat.mul_comm b (q + 1)] at h₁
    rw [Nat.mul_add] at h₂
    omega

/-- With S the rows of degree at least q + 1, let P be the sum over columns
    of their excess times their degree on S. Count intersections with all rows
    to bound P from above, then just within S to bound P from below. -/
private theorem double_excess_increases {q n : Nat} (hn : n + 1 = q * q + q) (hq : 2 ≤ q)
    (M : Fin n -> Fin n -> Bool) (h : IsK22Free M)
    (he : (q + 1) * n + 2 ≤ totalOnes M + 2 * q) :
    (q - 1) * (q * rowExcess M q) < (q - 1) * (q * rowExcess (transpose M) q) := by
  let t := q - 1
  have ht : t + 1 = q := by omega
  let E := rowExcess M q
  let F := rowExcess (transpose M) q
  let S := (finList n).filter (fun i => decide (q + 1 ≤ rowDeg M i))
  let b := degOn M S
  let f := fun j => colDeg M j - (q + 1)
  let P := sumList ((finList n).map (fun j => b j * f j))
  have hs : S.Sublist (finList n) := List.filter_sublist
  have hsum : sumList (S.map (rowDeg M)) = (q + 1) * S.length + E :=
    filter_excess (rowDeg M) (finList n) (Nat.le_refl _) (Nat.le_succ _)
  have hl : n + 2 ≤ S.length + 2 * q + E := by
    have hc : totalOnes M ≤ q * n + S.length + E := by
      have := count_high_rows (rowDeg M) (finList n) q
      rw [length_finList] at this
      exact this
    rw [Nat.succ_mul] at he
    omega
  have hex := double_excess_lt hn M h he
  -- Pair S with all rows and keep the column excess term.
  have hP : q * E + P + 2 ≤ q * F + 2 * E := by
    have hp := degOn_pair_bound M h S (finList n) (List.nodup_finRange n)
      (fun i _ => mem_finList i)
    rw [length_finList] at hp
    have hu := sumList_map_le _ _ (finList n) (fun j _ =>
      column_charge_strong q _ _ (degOn_le M j hs))
    simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale,
      degOn_sum] at hu
    change (q + 1) * sumList (S.map (rowDeg M)) + q * totalOnes M + P ≤
      _ + q * F at hu
    have h₁ : S.length * n + S.length = q * ((q + 1) * S.length) := by
      rw [← Nat.mul_succ, show n.succ = q * q + q from hn]
      grind
    have h₂ : n * (q * (q + 1)) = q * ((q + 1) * n) := by grind
    have h₃ := Nat.mul_le_mul_left q he
    rw [Nat.mul_add q _ 2, Nat.mul_add q (totalOnes M), Nat.mul_comm q 2,
      Nat.mul_left_comm q 2] at h₃
    rw [Nat.succ_mul, hsum, Nat.mul_add q] at hu
    rw [hsum] at hp
    omega
  -- Pair S with itself and sum the convexity gaps.
  have hG : t * (q * F) + 3 * E ≤ 2 * (t * P) + 3 * (E * E) := by
    have hp := degOn_pair_bound M h S S (hs.nodup (List.nodup_finRange n)) (fun _ hi => hi)
    have hh := hs.length_le
    rw [length_finList] at hh
    have hslack := double_square_slack q t n S.length E ht hq hn hh hl
    have hu := sumList_map_le _ _ (finList n) (fun j _ =>
      excess_gap q t (b j) (f j) ht (double_degree_cap hn M h he hex j))
    simp only [sumList_map_add, sumList_map_const, length_finList, sumList_map_scale] at hu
    change t * (q * F) + 3 * ((2 * t + 1) * sumList ((finList n).map (degOn M S))) ≤
      2 * t * P + 3 * (sumList ((finList n).map (fun j => degOn M S j * degOn M S j)) +
        n * (t * q)) at hu
    rw [degOn_sum, Nat.succ_mul (2 * t), hsum, Nat.mul_assoc 2 t P] at hu
    rw [hsum] at hp
    omega
  obtain ⟨k, hk, ha, hb⟩ := double_excess_numeric hn M h he
  -- Eliminate P. The strict numerical bound forces the orientation.
  have hnum := double_numeric q E k hq hex hk ha hb
  have hm := Nat.mul_le_mul_left t hP
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm t 2, Nat.mul_left_comm t 2] at hm
  dsimp only [t] at hm hG
  change (q - 1) * (q * E) < (q - 1) * (q * F)
  omega

/-- Two sizes below the projective-plane order, for every q ≥ 2. -/
theorem double_truncated_projective_upper_bound (q : Nat) (hq : 2 ≤ q)
    (M : Fin (q * q + q - 1) -> Fin (q * q + q - 1) -> Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * (q * q + q - 1) - (2 * q - 1) := by
  have hn : q * q + q - 1 + 1 = q * q + q := by omega
  apply Nat.le_of_not_gt
  intro hg
  have he : (q + 1) * (q * q + q - 1) + 2 ≤ totalOnes M + 2 * q := by omega
  have hr := double_excess_increases hn hq M h he
  rw [← totalOnes_transpose M] at he
  have hc := double_excess_increases hn hq (transpose M) (transpose_isK22Free M h) he
  exact Nat.lt_asymm hr hc

private theorem sumList_fin_last {n : Nat} (f : Fin (n + 1) → Nat) :
    sumList ((finList n).map (fun i => f i.castSucc)) + f (Fin.last n) =
      sumList ((finList (n + 1)).map f) := by
  simp only [finList, List.finRange_succ_last, List.map_append, List.map_map,
    Function.comp_def, List.map_singleton, sumList_append, sumList, Nat.add_zero]

/-- Deleting a row and a column meeting at a zero loses the sum of their degrees. -/
private theorem delete_last_pair {m : Nat} (M : Fin m → Fin m → Bool) (h : IsK22Free M)
    (k : Fin m) (hk : k.val + 1 = m) (hd : M k k = false) :
    ∃ N : Fin (m - 1) → Fin (m - 1) → Bool,
      IsK22Free N ∧ totalOnes N + rowDeg M k + colDeg M k = totalOnes M := by
  obtain ⟨n, hn⟩ := k
  change n + 1 = m at hk
  subst m
  let A : Fin n → Fin (n + 1) → Bool := fun i j => M i.castSucc j
  let N : Fin n → Fin n → Bool := fun i j => A i j.castSucc
  refine ⟨N, ?_, ?_⟩
  · intro i j x y hij hxy
    exact h i.castSucc j.castSucc x.castSucc y.castSucc
      (fun he => hij (Fin.castSucc_inj.mp he)) (fun he => hxy (Fin.castSucc_inj.mp he))
  · have h₁ : totalOnes A + rowDeg M (Fin.last n) = totalOnes M :=
      sumList_fin_last (rowDeg M)
    have h₂ : totalOnes (transpose N) + colDeg A (Fin.last n) = totalOnes (transpose A) :=
      sumList_fin_last (rowDeg (transpose A))
    rw [totalOnes_transpose, totalOnes_transpose] at h₂
    have h₃ : colDeg A (Fin.last n) + (if M (Fin.last n) (Fin.last n) then 1 else 0) =
        colDeg M (Fin.last n) :=
      sumList_fin_last (fun i => if M i (Fin.last n) then 1 else 0)
    change M (Fin.last n) (Fin.last n) = false at hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h₃
    change totalOnes N + rowDeg M (Fin.last n) + colDeg M (Fin.last n) = totalOnes M
    omega

/-- Delete the final vertical line and the slope point p - 1 from the first
    truncation. They are nonincident and each has degree p. -/
theorem pg2DoubleTrunc_witness (p : Nat) (hp : IsPrimeNat p) :
    ∃ M : Fin (p * p + p - 1) → Fin (p * p + p - 1) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 1) - (2 * p - 1) := by
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  let k : Fin (p * p + p) := ⟨p * p + p - 1, by omega⟩
  have hk : k.val + 1 = p * p + p := by dsimp [k]; omega
  have hge : ¬ k.val < p * p := by omega
  have hd : pg2Trunc p k k = false := by simp [pg2Trunc, pg2Inc, hge, k.isLt]
  have hr : rowDeg (pg2Trunc p) k = p := by
    have hl : pg2Inc p k.castSucc (Fin.last (p * p + p)) = true := by
      simp [pg2Inc, hge, k.isLt, show ¬ p * p + p < p * p by omega]
    have h : rowDeg (pg2Trunc p) k +
        (if pg2Inc p k.castSucc (Fin.last (p * p + p)) then 1 else 0) =
        rowDeg (pg2Inc p) k.castSucc :=
      sumList_fin_last (fun j => if pg2Inc p k.castSucc j then 1 else 0)
    rw [hl, pg2_row_deg_eq p hpos] at h
    exact Nat.add_right_cancel h
  have hc : colDeg (pg2Trunc p) k = p := by
    let f := fun l : Nat => if l < p * p then l / p == k.val - p * p else false
    have hf : (fun i => pg2Trunc p i k) = (fun i : Fin (p * p + p) => f i.val) := by
      funext i
      simp [pg2Trunc, pg2Inc, hge, k.isLt, i.isLt, f, BEq.comm]
    unfold colDeg
    rw [hf, countBool_finList_eq_countRange, countRange_add]
    have ha : countRange (p * p) f = p := by
      unfold countRange
      rw [sumList_map_eq _ (fun i => if i / p == k.val - p * p then 1 else 0)
        (List.range (p * p)) (fun i hi => by simp [f, List.mem_range.mp hi])]
      exact countRange_vert_line p _ hpos (by omega)
    have hz (i : Nat) : f (p * p + i) = false := by
      simp [f, show ¬ p * p + i < p * p by omega]
    simp [ha, hz, sumList_map_const]
  obtain ⟨M, hm, he⟩ := delete_last_pair (pg2Trunc p) (pg2Trunc_isK22Free p hp) k hk hd
  refine ⟨M, hm, ?_⟩
  rw [hr, hc, pg2Trunc_ones_eq p hpos] at he
  have ht : (p + 1) * (p * p + p - 1) + (p + 1) = (p + 1) * (p * p + p) := by
    rw [← Nat.mul_succ, show (p * p + p - 1).succ = p * p + p by omega]
  omega

/-- Exact square value two sizes below a projective plane, for every prime p. -/
theorem zarankiewicz_k22_prime_double_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p - 1) -> Fin (p * p + p - 1) -> Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 1) - (2 * p - 1)) ∧
    (∀ M : Fin (p * p + p - 1) -> Fin (p * p + p - 1) -> Bool,
      IsK22Free M -> totalOnes M ≤ (p + 1) * (p * p + p - 1) - (2 * p - 1)) :=
  ⟨pg2DoubleTrunc_witness p hp, double_truncated_projective_upper_bound p hp.1⟩

/-! ## Section 9: Selecting dense rows

For k ≤ m the selection lemma keeps k rows. If e ≥ qm + k, their
combined degree is at least (q+1)k. An excess above q+1 and a
shortfall below q on opposite ends of the degree list can raise
this guarantee further.
-/

/-- Among at least h nonnegative integer weights of total at least u ≤ h,
    one can retain u units of weight in exactly h positions. -/
private theorem spread_select_weight {α : Type} (xs : List α) (g : α → Nat) (h u : Nat)
    (hh : u ≤ h) (hl : h ≤ xs.length) (hx : u ≤ sumList (xs.map g)) :
    ∃ S : List α, S.Sublist xs ∧ S.length = h ∧ u ≤ sumList (S.map g) := by
  induction xs generalizing h u with
  | nil =>
    have : h = 0 := by simpa using hl
    exact ⟨[], List.Sublist.refl _, this.symm, hx⟩
  | cons i xs ih =>
    rw [List.length_cons] at hl
    by_cases hfull : h = xs.length + 1
    · exact ⟨i :: xs, List.Sublist.refl _, hfull.symm, hx⟩
    rw [List.map_cons, sumList_cons] at hx
    by_cases hz : g i = 0
    · obtain ⟨S, hs, hn, hu⟩ := ih h u hh (by omega) (by omega)
      exact ⟨S, hs.cons _, hn, hu⟩
    cases h with
    | zero => exact ⟨[], List.nil_sublist _, rfl, by simp [sumList]; omega⟩
    | succ h =>
      obtain ⟨S, hs, hn, hu⟩ := ih h (u - g i) (by omega) (by omega) (by omega)
      refine ⟨i :: S, hs.cons_cons _, by rw [List.length_cons, hn], ?_⟩
      rw [List.map_cons, sumList_cons]
      omega

private theorem spread_complement {α : Type} (f : α → Nat) {R xs : List α}
    (hr : R.Sublist xs) :
    ∃ S : List α, S.Sublist xs ∧ R.length + S.length = xs.length ∧
      sumList (R.map f) + sumList (S.map f) = sumList (xs.map f) := by
  induction hr with
  | slnil => exact ⟨[], List.Sublist.refl _, rfl, rfl⟩
  | cons i _ ih =>
    obtain ⟨S, hs, hn, he⟩ := ih
    refine ⟨i :: S, hs.cons_cons _, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.map_cons, sumList_cons] <;> omega
  | cons_cons i _ ih =>
    obtain ⟨S, hs, hn, he⟩ := ih
    refine ⟨S, hs.cons _, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.map_cons, sumList_cons] <;> omega

private theorem spread_partition {α : Type} (xs : List α) (f : α → Nat) (q : Nat) :
    let H := xs.filter (fun i => decide (q + 1 ≤ f i))
    let L := xs.filter (fun i => decide (f i ≤ q))
    H.length + L.length = xs.length ∧
      sumList (H.map (fun i => f i - (q + 1))) = sumList (xs.map (fun i => f i - (q + 1))) ∧
      sumList (L.map (fun i => q - f i)) = sumList (xs.map (fun i => q - f i)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    dsimp only at ih ⊢
    by_cases hi : f i ≤ q
    · have hj : ¬ q + 1 ≤ f i := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hi, hj, ↓reduceIte,
        List.length_cons, List.map_cons, sumList_cons]
      omega
    · have hj : q + 1 ≤ f i := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hi, hj, ↓reduceIte,
        List.length_cons, List.map_cons, sumList_cons]
      omega

/-- If there are u units of excess above q+1 and u units of shortfall below q,
    we can improve the dense selection by u. Select h high rows while keeping
    excess, or discard the complementary number of low rows with shortfall. -/
private theorem select_spread_rows {α : Type} (xs : List α) (f : α → Nat) (q h u : Nat)
    (hh : u ≤ h) (hl : h + u ≤ xs.length) (he : q * xs.length + h ≤ sumList (xs.map f))
    (hx : u ≤ sumList (xs.map (fun i => f i - (q + 1))))
    (hw : u ≤ sumList (xs.map (fun i => q - f i))) :
    ∃ S : List α, S.Sublist xs ∧ S.length = h ∧ (q + 1) * h + u ≤ sumList (S.map f) := by
  let H := xs.filter (fun i => decide (q + 1 ≤ f i))
  let L := xs.filter (fun i => decide (f i ≤ q))
  obtain ⟨hn, hp, hm⟩ := spread_partition xs f q
  change H.length + L.length = xs.length at hn
  by_cases hk : h ≤ H.length
  · obtain ⟨S, hs, hslen, hu⟩ := spread_select_weight H (fun i => f i - (q + 1)) h u
      hh hk (hp.symm ▸ hx)
    refine ⟨S, hs.trans List.filter_sublist, hslen, ?_⟩
    have hsum := sumList_map_eq (fun i => (q + 1) + (f i - (q + 1))) f S (fun i hi =>
      Nat.add_sub_of_le (of_decide_eq_true (List.mem_filter.mp (hs.subset hi)).2))
    rw [sumList_map_add, sumList_map_const, hslen, Nat.mul_comm h] at hsum
    omega
  · obtain ⟨R, hr, hrlen, hu⟩ := spread_select_weight L (fun i => q - f i) (xs.length - h) u
      (by omega) (by omega) (hm.symm ▸ hw)
    obtain ⟨S, hs, hlen, hsum⟩ := spread_complement f (hr.trans List.filter_sublist)
    refine ⟨S, hs, by omega, ?_⟩
    have hlo := sumList_map_eq (fun i => f i + (q - f i)) (fun _ => q) R (fun i hi =>
      Nat.add_sub_of_le (of_decide_eq_true (List.mem_filter.mp (hr.subset hi)).2))
    rw [sumList_map_add, sumList_map_const, hrlen, Nat.mul_comm _ q, Nat.mul_sub] at hlo
    have := Nat.mul_le_mul_left q (show h ≤ xs.length by omega)
    rw [Nat.succ_mul]
    omega

/-- A degree total at least q times the number of rows plus h guarantees
    a sublist of exactly h rows with average degree at least q + 1. -/
private theorem select_dense_rows {α : Type} (xs : List α) (f : α → Nat) (q h : Nat)
    (hh : h ≤ xs.length) (he : q * xs.length + h ≤ sumList (xs.map f)) :
    ∃ S : List α, S.Sublist xs ∧ S.length = h ∧ (q + 1) * h ≤ sumList (S.map f) := by
  exact select_spread_rows xs f q h 0 (Nat.zero_le _) hh he (Nat.zero_le _) (Nat.zero_le _)

/-- Apply the discrete column bound to a sublist of rows without
    reindexing the matrix. -/
theorem k22_selected_rows_bound {m n : Nat} (t : Nat)
    (M : Fin m → Fin n → Bool) (h : IsK22Free M)
    (S : List (Fin m)) (hs : S.Nodup) :
    2 * t * sumList (S.map (rowDeg M)) + S.length ≤
      S.length * S.length + n * (t * (t + 1)) := by
  have hp := degOn_pair_bound M h S S hs (fun _ hi => hi)
  have hu := sumList_map_le _ _ (finList n) (fun j _ => discrete_square t (degOn M S j))
  rw [sumList_map_scale, degOn_sum, Nat.succ_mul, sumList_map_add,
    sumList_map_const, length_finList] at hu
  omega

/-- If k rows at the target average would violate the pair bound,
    the whole matrix has strictly fewer than q*m + k ones. -/
theorem k22_dense_rows_bound {m n : Nat} (q k t : Nat) (hk : k ≤ m)
    (hgap : k * k + n * (t * (t + 1)) < 2 * t * ((q + 1) * k) + k)
    (M : Fin m → Fin n → Bool) (h : IsK22Free M) :
    totalOnes M < q * m + k := by
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨S, hs, hl, hd⟩ := select_dense_rows (finList m) (rowDeg M) q k
    (by rw [length_finList]; exact hk) (by rw [length_finList]; exact he)
  have hb := k22_selected_rows_bound t M h S (hs.nodup (List.nodup_finRange m))
  rw [hl] at hb
  have := Nat.mul_le_mul_left (2 * t) hd
  omega

/-- A common bound at q²+t columns. For t ≤ q one may take
    b = (q-t)(q-t-1)/2 whenever b(b+1) < 2t. This includes
    t = q, q-1, q-2 with b = 0, 0, 1 for q ≥ 1, 2, 4 respectively. -/
theorem k22_near_square_bound (q t b : Nat) {m n : Nat} (hn : n = q * q + t)
    (hb : q * q + t * t + t ≤ 2 * (q * t) + q + 2 * b)
    (hgap : b * (b + 1) < 2 * t) (hm : q * t + b ≤ m)
    (M : Fin m → Fin n → Bool) (h : IsK22Free M) :
    totalOnes M ≤ q * m + (q * t + b) := by
  subst n
  have hx (a : Nat) :
      (q * t + a) * (q * t + a) + (q * q + t) * (t * (t + 1)) + 2 * t * a ≤
        2 * t * ((q + 1) * (q * t + a)) + q * t + a * a + 2 * t * b := by
    have := Nat.mul_le_mul_left t hb
    grind
  rw [Nat.mul_succ] at hgap
  rcases Nat.eq_or_lt_of_le hm with he | he
  · subst m
    have hp := k22_discrete_column_bound t M h
    apply Nat.le_of_not_gt
    intro hg
    rw [← Nat.succ_mul] at hg
    change (q + 1) * (q * t + b) < totalOnes M at hg
    have hu := Nat.mul_le_mul_left (2 * t) (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ] at hu
    have := hx b
    omega
  · have hi := hx (b + 1)
    rw [Nat.mul_succ (2 * t), Nat.succ_mul b, Nat.mul_succ b] at hi
    have hu := k22_dense_rows_bound (n := q * q + t) q (q * t + (b + 1)) t
      (by omega) (by omega) M h
    omega

/-! ## Section 10: The three-deletion upper bound -/

/-- At order three the selected five rows saturate the pair bound.
    Each column must then contain two selected ones. Combine that fact
    with the mixed pair count in one pointwise inequality. -/
private theorem triple_ten (M : Fin 10 → Fin 10 → Bool) (h : IsK22Free M) :
    totalOnes M ≤ 34 := by
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨S, hs, hl, hd⟩ := select_dense_rows (finList 10) (rowDeg M) 3 5
    (by rw [length_finList]; decide) (by rw [length_finList]; exact he)
  let b := degOn M S
  let d := degOn M (finList 10)
  have hp := degOn_pair_bound M h S S (hs.nodup (List.nodup_finRange 10)) (fun _ hi => hi)
  have hc := degOn_pair_bound M h S (finList 10) (List.nodup_finRange 10)
    (fun i _ => mem_finList i)
  rw [hl] at hp
  rw [hl, length_finList] at hc
  have hj (j : Fin 10) :
      2 * d j + 40 * b j ≤ b j * d j + 40 + 10 * (b j * b j) := by
    have hj' : d j ≤ 10 := by
      have := countBool_le_length (fun i => M i j) (finList 10)
      rw [length_finList] at this
      exact this
    rcases Nat.le_total (b j) 2 with hb | hb
    · have hh := Nat.mul_le_mul_left (2 - b j) hj'
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (b j) 10] at hh
      have := discrete_square 1 (b j)
      omega
    · have hm := Nat.mul_le_mul_right (d j) hb
      have hv : 4 * b j ≤ b j * b j + 4 := by
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hb
        rw [hx]
        grind
      omega
  have hu := sumList_map_le _ _ (finList 10) (fun j _ => hj j)
  simp only [sumList_map_add, sumList_map_scale, sumList_map_const, length_finList,
    d, b, degOn_sum] at hu
  change 34 < sumList ((finList 10).map (rowDeg M)) at he
  omega

/-- Three deletions on each side, including the equality case of the
    selected-row estimate at q = 3. -/
theorem triple_truncated_projective_upper_bound (q : Nat) (hq : 2 ≤ q)
    (M : Fin (q * q + q - 2) → Fin (q * q + q - 2) → Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * (q * q + q - 2) - (3 * q - 3) := by
  by_cases h₂ : q = 2
  · subst q
    have hb := k22_discrete_column_bound 2 M h
    omega
  by_cases h₃ : q = 3
  · subst q
    exact triple_ten M h
  let t := q - 2
  let n := q * q + q - 2
  have ht : q = t + 2 := by omega
  have hn : n = q * q + t := by omega
  have hqt : q * t + 2 * q = q * q := by rw [ht]; grind
  have hb : q * q + t * t + t = 2 * (q * t) + q + 2 * 1 := by rw [ht]; grind
  have hu := k22_near_square_bound q t 1 hn (Nat.le_of_eq hb) (by omega)
    (show q * t + 1 ≤ n by omega) M h
  change totalOnes M ≤ (q + 1) * n - (3 * q - 3)
  rw [Nat.succ_mul]
  omega

/-! ## Section 11: Mixed truncations with one point removed

For q > 0 and n = q² + q columns, the selected-row inequality limits the number
of ones to q*m + q² for m ≥ q². At prime orders this is sharp throughout
q² ≤ m ≤ q² + q, including the rectangle of dimensions N - 2 by N - 1.
-/

/-- The q²-row endpoint saturates the discrete bound. Above it, selecting
    q² + 1 rows at average degree q + 1 would exceed that bound by 2q. -/
theorem mixed_truncated_projective_upper_bound (q m : Nat) (hq : 0 < q) (hm : q * q ≤ m)
    (M : Fin m → Fin (q * q + q) → Bool) (h : IsK22Free M) :
    totalOnes M ≤ q * m + q * q := by
  exact k22_near_square_bound q q 0 rfl (by omega) (by omega) hm M h

/-- All p² nonvertical affine lines retain p + 1 points, while the
    surviving vertical lines retain p points each. -/
theorem pg2MixedTrunc_witness (p : Nat) (hp : IsPrimeNat p)
    (m : Nat) (hlo : p * p ≤ m) (hhi : m ≤ p * p + p) :
    ∃ M : Fin m → Fin (p * p + p) → Bool, IsK22Free M ∧ totalOnes M = p * m + p * p := by
  let inc : Fin m → Fin (p * p + p) := fun i => ⟨i.val, by omega⟩
  let M := fun i => pg2Trunc p (inc i)
  refine ⟨M, ?_, ?_⟩
  · intro i k j l hik hjl
    exact pg2Trunc_isK22Free p hp (inc i) (inc k) j l
      (fun eq => hik (Fin.ext (congrArg (@Fin.val (p * p + p)) eq))) hjl
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hd (i : Fin m) : rowDeg M i = p + (if i.val < p * p then 1 else 0) := by
    let k := inc i
    have hl : pg2Inc p k.castSucc (Fin.last (p * p + p)) = !(decide (i.val < p * p)) := by
      simp [pg2Inc, k.isLt, show ¬ p * p + p < p * p by omega]
      rfl
    have hr : rowDeg M i + (if pg2Inc p k.castSucc (Fin.last (p * p + p)) then 1 else 0) =
        rowDeg (pg2Inc p) k.castSucc :=
      sumList_fin_last (fun j => if pg2Inc p k.castSucc j then 1 else 0)
    rw [hl, pg2_row_deg_eq p hpos] at hr
    by_cases hi : i.val < p * p <;> simp [hi] at hr ⊢ <;> omega
  have hc : sumList ((finList m).map (fun i => if i.val < p * p then 1 else 0)) = p * p := by
    have he := countBool_finList_eq_countRange m (fun i => decide (i < p * p))
    simp only [countBool, decide_eq_true_eq] at he
    rw [he, show m = p * p + (m - p * p) by omega, countRange_add]
    have ha : countRange (p * p) (fun i => decide (i < p * p)) = p * p := by
      unfold countRange
      rw [sumList_map_eq _ (fun _ => 1) (List.range (p * p))
        (fun i hi => by simp [List.mem_range.mp hi]), sumList_map_const, List.length_range, Nat.mul_one]
    have hge (i : Nat) : ¬ p * p + i < p * p := by omega
    simp [ha, hge, sumList_map_const]
  unfold totalOnes
  rw [sumList_map_eq _ _ (finList m) (fun i _ => hd i), sumList_map_add, hc,
    sumList_map_const, length_finList, Nat.mul_comm m]

/-- Exact mixed family for every prime p and every m from p² through p² + p. -/
theorem zarankiewicz_k22_prime_mixed_family_exact (p : Nat) (hp : IsPrimeNat p)
    (m : Nat) (hlo : p * p ≤ m) (hhi : m ≤ p * p + p) :
    (∃ M : Fin m → Fin (p * p + p) → Bool, IsK22Free M ∧ totalOnes M = p * m + p * p) ∧
    (∀ M : Fin m → Fin (p * p + p) → Bool, IsK22Free M → totalOnes M ≤ p * m + p * p) :=
  ⟨pg2MixedTrunc_witness p hp m hlo hhi,
    mixed_truncated_projective_upper_bound p m (Nat.lt_of_lt_of_le (by decide) hp.1) hlo⟩

/-- Exact value after two line deletions and one point deletion at every prime order. -/
theorem zarankiewicz_k22_prime_mixed_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p - 1) → Fin (p * p + p) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 1) - (p - 1)) ∧
    (∀ M : Fin (p * p + p - 1) → Fin (p * p + p) → Bool,
      IsK22Free M → totalOnes M ≤ (p + 1) * (p * p + p - 1) - (p - 1)) := by
  have hpos := hp.1
  rw [show (p + 1) * (p * p + p - 1) - (p - 1) = p * (p * p + p - 1) + p * p by
    rw [Nat.succ_mul]; omega]
  exact zarankiewicz_k22_prime_mixed_family_exact p hp _ (by omega) (by omega)

/-! ## Section 12: The four-deletion upper bound

Here the selected rows can satisfy the pair bound with six units
of slack. Count their intersections with all rows as well to rule
out the remaining possibilities.
-/

private theorem sumList_single_weight {α : Type} [DecidableEq α] (a : α) (c : Nat)
    (xs : List α) (hd : xs.Nodup) (ha : a ∈ xs) :
    sumList (xs.map (fun x => if x = a then c else 0)) = c := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hd
    by_cases h : x = a
    · subst x
      have hz := sumList_map_eq (fun y => if y = a then c else 0)
        (fun _ => 0) xs (fun y hy => ite_eq_right (fun he : y = a => hx (he ▸ hy)))
      simp [sumList, hz, sumList_map_const]
    · rw [List.map_cons, sumList, ite_eq_right h, Nat.zero_add]
      exact ih hs ((List.mem_cons.mp ha).resolve_left (Ne.symm h))

/-- A column with at least q + 2 ones forces at least two units of
    shortfall below q among the row degrees. Count all columns meeting it. -/
private theorem quad_shortfall {q n : Nat} (hn : n + 3 = q * q + q)
    (M : Fin n → Fin n → Bool) (h : IsK22Free M) (hx : 0 < rowExcess (transpose M) q) :
    2 ≤ sumList ((finList n).map (fun i => q - rowDeg M i)) := by
  have hj : ∃ j, q + 2 ≤ colDeg M j := by
    apply Classical.byContradiction
    intro hno
    have hz := sumList_map_eq (fun j => rowDeg (transpose M) j - (q + 1))
      (fun _ => 0) (finList n) (fun j _ => Nat.sub_eq_zero_of_le
        (Nat.le_of_not_gt (fun hg => hno ⟨j, hg⟩)))
    rw [sumList_map_const, Nat.mul_zero] at hz
    unfold rowExcess at hx
    omega
  obtain ⟨j, hj⟩ := hj
  let A := transpose M
  let b := degOn A [j]
  let d := degOn A (finList n)
  have hp := degOn_pair_bound A (transpose_isK22Free M h) [j] (finList n)
    (List.nodup_finRange n) (fun i _ => mem_finList i)
  simp only [List.length_cons, List.length_nil, length_finList, Nat.zero_add, Nat.one_mul,
    List.map_singleton, sumList, Nat.add_zero] at hp
  change sumList ((finList n).map (fun i => b i * d i)) + 1 ≤ n + colDeg M j at hp
  have hb : sumList ((finList n).map b) = colDeg M j := by
    unfold b
    rw [degOn_sum]
    exact Nat.add_zero _
  have hu (i : Fin n) : q * b i ≤ b i * d i + (q - rowDeg M i) := by
    have hi : b i = if M i j then 1 else 0 := Nat.add_zero _
    rw [hi, show d i = rowDeg M i from rfl]
    split <;> simp only [Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul] <;> omega
  have hs := sumList_map_le _ _ (finList n) (fun i _ => hu i)
  rw [sumList_map_scale, hb, sumList_map_add] at hs
  have hm := Nat.mul_le_mul_left (q - 1) hj
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_add, Nat.mul_two] at hm
  omega

/-- At side 9 the discrete inequality leaves no slack at 30 incidences.
    Any degree outside {3, 4} would incur a positive extra term. -/
private theorem quad_nine_regular (M : Fin 9 → Fin 9 → Bool) (h : IsK22Free M)
    (he : 30 ≤ totalOnes M) (i : Fin 9) : 3 ≤ rowDeg M i ∧ rowDeg M i ≤ 4 := by
  apply Classical.byContradiction
  intro hno
  have hi (j : Fin 9) :
      7 * rowDeg M j + (if j = i then 1 else 0) ≤ rowDeg M j * rowDeg M j + 12 := by
    by_cases hji : j = i
    · subst j
      have := discrete_square 2 (rowDeg M i)
      have := discrete_square 4 (rowDeg M i)
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right hji, Nat.add_zero]
      exact discrete_square 3 (rowDeg M j)
  have hu := sumList_map_le _ _ (finList 9) (fun j _ => hi j)
  rw [sumList_map_add, sumList_map_scale, sumList_single_weight i 1 (finList 9) (List.nodup_finRange _)
    (mem_finList i), sumList_map_add, sumList_map_const, length_finList] at hu
  have hp := degOn_pair_bound (transpose M) (transpose_isK22Free M h) (finList 9) (finList 9)
    (List.nodup_finRange 9) (fun _ hj => hj)
  rw [length_finList] at hp
  change sumList ((finList 9).map (fun i => rowDeg M i * rowDeg M i)) + 9 ≤
    9 * 9 + totalOnes (transpose M) at hp
  rw [totalOnes_transpose] at hp
  change 7 * totalOnes M + 1 ≤ _ at hu
  omega

/-- At side 17, the gap in the pair bound at 4 and 5 is at most 12.
    Each unit above five uses at least two units of gap. -/
private theorem quad_four_excess (M : Fin 17 → Fin 17 → Bool) (h : IsK22Free M)
    (he : 75 ≤ totalOnes M) : rowExcess M 4 ≤ 6 := by
  have hi (i : Fin 17) :
      9 * rowDeg M i + 2 * (rowDeg M i - 5) ≤
        rowDeg M i * rowDeg M i + 20 := by
    have := discrete_square 4 (rowDeg M i)
    have := discrete_square 5 (rowDeg M i)
    omega
  have hu := sumList_map_le _ _ (finList 17) (fun i _ => hi i)
  simp only [sumList_map_add, sumList_map_scale, sumList_map_const, length_finList] at hu
  change 9 * totalOnes M + 2 * rowExcess M 4 ≤
      sumList ((finList 17).map (fun i => rowDeg M i * rowDeg M i)) + 17 * 20 at hu
  have hp := degOn_pair_bound (transpose M) (transpose_isK22Free M h) (finList 17) (finList 17)
    (List.nodup_finRange 17) (fun _ hj => hj)
  rw [length_finList] at hp
  change sumList ((finList 17).map (fun i => rowDeg M i * rowDeg M i)) + 17 ≤
    17 * 17 + totalOnes (transpose M) at hp
  rw [totalOnes_transpose] at hp
  omega

/-- At side nine the column degrees are 3 or 4. This improves the
    coefficient of the gap b(b-1) from one to one half. -/
private theorem quad_nine (M : Fin 9 → Fin 9 → Bool) (h : IsK22Free M) :
    totalOnes M ≤ 29 := by
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨S, hs, hl, hd⟩ := select_dense_rows (finList 9) (rowDeg M) 3 3
    (by rw [length_finList]; decide) (by rw [length_finList]; exact he)
  let b := degOn M S
  let d := degOn M (finList 9)
  have hp := degOn_pair_bound M h S S (hs.nodup (List.nodup_finRange 9)) (fun _ hi => hi)
  have hc := degOn_pair_bound M h S (finList 9) (List.nodup_finRange 9)
    (fun i _ => mem_finList i)
  rw [hl] at hp
  rw [hl, length_finList] at hc
  have hj (j : Fin 9) :
      9 * b j + 2 * d j ≤ 2 * (b j * d j) + 8 + b j * b j := by
    have hr : 3 ≤ d j ∧ d j ≤ 4 := quad_nine_regular (transpose M) (transpose_isK22Free M h)
      (by rw [totalOnes_transpose]; exact he) j
    rcases (show d j = 3 ∨ d j = 4 by omega) with h₃ | h₄
    · rw [h₃, Nat.mul_comm (b j)]
      have := discrete_square 1 (b j)
      omega
    · rw [h₄, Nat.mul_comm (b j)]
      have := Nat.le_mul_self (b j)
      omega
  have hu := sumList_map_le _ _ (finList 9) (fun j _ => hj j)
  simp only [sumList_map_add, sumList_map_scale, sumList_map_const, length_finList,
    d, b, degOn_sum] at hu
  change 29 < sumList ((finList 9).map (rowDeg M)) at he
  omega

/-- Weight the degree deficit of a column by its b selected incidences.
    For q = t+3, any cost above t+1 per unit of deficit is covered by
    (b-t)(b-t-1). A column over target contributes at most (t+1) times
    its excess to the error term. -/
private theorem quad_charge (q t b d : Nat) (ht : q = t + 3) (hb : b ≤ d) :
    (q + 1) * b + (t + 1) * d + (2 * t + 1) * b ≤
      b * d + (t + 1) * (q + 1) + (t + 1) * (d - (q + 1)) + b * b + t * (t + 1) := by
  have hg := discrete_square t b
  by_cases hd : q + 1 ≤ d
  · have hx := Nat.mul_le_mul_right b hd
    rw [Nat.mul_comm d b] at hx
    have hy := congrArg (fun a => (t + 1) * a) (Nat.sub_add_cancel hd)
    rw [Nat.mul_add] at hy
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : d ≤ q + 1), Nat.mul_zero]
  by_cases hl : b ≤ t + 1
  · have hx := Nat.mul_le_mul_right (q + 1 - d) hl
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b (q + 1)] at hx
    have h₁ := Nat.mul_le_mul_left b (show d ≤ q + 1 by omega)
    have h₂ := Nat.mul_le_mul_left (t + 1) (show d ≤ q + 1 by omega)
    rw [Nat.mul_comm b (q + 1)] at h₁
    omega
  have hx : (b = t + 2 ∧ d = t + 2) ∨ (b = t + 2 ∧ d = t + 3) ∨
      (b = t + 3 ∧ d = t + 3) := by omega
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ht] <;> grind

/-- Combine the internal and mixed pair counts for a k-row selection.
    The first inequality limits the improvement u above target. The
    second ties that improvement to the opposite excess. -/
private theorem quad_selection_bound {q t n k u : Nat} (ht : q = t + 3)
    (hn : n = t * t + 7 * t + 9) (hk : k = t * t + 3 * t + 3)
    (M : Fin n → Fin n → Bool) (h : IsK22Free M) (he : q * n + k ≤ totalOnes M)
    (S : List (Fin n)) (hs : S.Sublist (finList n)) (hl : S.length = k)
    (hd : (q + 1) * k + u ≤ sumList (S.map (rowDeg M))) :
    2 * t * u ≤ 6 ∧ 2 * q + (q + 2 * t) * u ≤
      6 + (t + 1) * rowExcess (transpose M) q := by
  have hnd := hs.nodup (List.nodup_finRange n)
  constructor
  · have hp := k22_selected_rows_bound t M h S hnd
    rw [hl] at hp
    have hu := Nat.mul_le_mul_left (2 * t) hd
    rw [Nat.mul_add] at hu
    have hi : k * k + n * (t * (t + 1)) = 2 * t * ((q + 1) * k) + k + 6 := by
      rw [hn, ht, hk]
      grind
    omega
  have hp := degOn_pair_bound M h S S hnd (fun _ hi => hi)
  have hc := degOn_pair_bound M h S (finList n) (List.nodup_finRange n)
    (fun i _ => mem_finList i)
  rw [hl] at hp
  rw [hl, length_finList] at hc
  have hu := sumList_map_le _ _ (finList n) (fun j _ =>
    quad_charge q t _ _ ht (degOn_le M j hs))
  simp only [sumList_map_add, sumList_map_scale, sumList_map_const, length_finList,
    degOn_sum] at hu
  rw [Nat.succ_mul q, Nat.succ_mul (2 * t)] at hu
  have hd' := Nat.mul_le_mul_left (q + 2 * t) hd
  rw [Nat.mul_add, Nat.add_mul q (2 * t), Nat.add_mul q (2 * t), Nat.add_mul q (2 * t)] at hd'
  have he' := Nat.mul_le_mul_left (t + 1) he
  change _ ≤ (t + 1) * sumList ((finList n).map (rowDeg M)) at he'
  simp only [Nat.mul_one] at hu
  have hi : q * ((q + 1) * k) + 2 * t * ((q + 1) * k) + (t + 1) * (q * n + k) + 2 * k + 6 =
      k * n + (t + 1) * (n * q + n) + k * k + t * (n * t + n) + 2 * q := by
    rw [hn, ht, hk]
    grind
  change 2 * q + (q + 2 * t) * u ≤ 6 + (t + 1) *
    sumList ((finList n).map (fun j => degOn M (finList n) j - (q + 1)))
  rw [Nat.add_mul]
  omega

/-- Orient the matrix so the column excess F is the smaller one.
    If F is positive, a column over target forces two units of row
    shortfall below q. Hence the selection can gain min(F,2) ones. -/
private theorem quad_oriented {q n : Nat} (hq : 4 ≤ q) (hn : n + 3 = q * q + q)
    (M : Fin n → Fin n → Bool) (h : IsK22Free M)
    (hor : rowExcess (transpose M) q ≤ rowExcess M q) :
    totalOnes M ≤ (q + 1) * n - (4 * q - 5) := by
  let t := q - 3
  let k := t * t + 3 * t + 3
  let F := rowExcess (transpose M) q
  let u := min F 2
  have ht : q = t + 3 := by omega
  have hn' : n = t * t + 7 * t + 9 := by
    rw [ht] at hn
    have hx : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by grind
    omega
  have hk : k + 4 * q = n + 6 := by unfold k; omega
  apply Nat.le_of_not_gt
  intro hg
  rw [Nat.succ_mul] at hg
  have he : q * n + k ≤ totalOnes M := by omega
  have hw : u ≤ sumList ((finList n).map (fun i => q - rowDeg M i)) := by
    by_cases hf : 0 < F
    · exact Nat.le_trans (Nat.min_le_right _ _) (quad_shortfall hn M h hf)
    · omega
  obtain ⟨S, hs, hl, hd⟩ := select_spread_rows (finList n) (rowDeg M) q k u
    (by unfold k; omega) (by rw [length_finList]; omega)
    (by rw [length_finList]; exact he) (Nat.le_trans (Nat.min_le_left _ _) hor) hw
  obtain ⟨ha, hb⟩ := quad_selection_bound ht hn' (show k = _ from rfl) M h he S hs hl hd
  change 2 * q + (q + 2 * t) * u ≤ 6 + (t + 1) * F at hb
  by_cases h₀ : F = 0
  · rw [h₀, Nat.mul_zero] at hb
    omega
  by_cases h₁ : F = 1
  · rw [show u = 1 by omega, h₁, Nat.mul_one, Nat.mul_one] at hb
    omega
  rw [show u = 2 by omega, Nat.mul_two] at ha hb
  have ht₁ : t = 1 := by omega
  have hF : F ≤ 6 := by
    have hq₄ : q = 4 := by omega
    rw [ht₁] at hn'
    have hn₁₇ : n = 17 := hn'
    clear hn'
    unfold F
    rw [hq₄]
    subst n
    apply quad_four_excess (transpose M) (transpose_isK22Free M h)
    rw [totalOnes_transpose]
    rw [hq₄] at he
    omega
  rw [ht₁] at hb
  omega

/-- Four deletions on each side, with an upper bound valid at all
    integer orders q ≥ 2, including q = 4. -/
theorem quadruple_truncated_projective_upper_bound (q : Nat) (hq : 2 ≤ q)
    (M : Fin (q * q + q - 3) → Fin (q * q + q - 3) → Bool) (h : IsK22Free M) :
    totalOnes M ≤ (q + 1) * (q * q + q - 3) - (4 * q - 5) := by
  by_cases h₂ : q = 2
  · subst q
    have := k22_discrete_column_bound 2 M h
    omega
  by_cases h₃ : q = 3
  · subst q
    exact quad_nine M h
  have hn : q * q + q - 3 + 3 = q * q + q := by omega
  have hq' : 4 ≤ q := by omega
  rcases Nat.le_total (rowExcess (transpose M) q) (rowExcess M q) with hc | hr
  · exact quad_oriented hq' hn M h hc
  · rw [← totalOnes_transpose M]
    exact quad_oriented hq' hn (transpose M) (transpose_isK22Free M h) hr

/-! ## Section 13: Deleting a pencil and a transversal -/

/-- Skip any one index, retaining a summation formula and all remaining indices. -/
private theorem fin_skip {m : Nat} (a : Fin m) :
    ∃ f : Fin (m - 1) → Fin m,
      (∀ i j, f i = f j → i = j) ∧
      (∀ b, b ≠ a → ∃ i, f i = b) ∧
      (∀ g : Fin m → Nat, sumList ((finList (m - 1)).map (fun i => g (f i))) + g a =
        sumList ((finList m).map g)) := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases a using Fin.cases with
    | zero =>
      refine ⟨Fin.succ, fun _ _ h => Fin.succ_inj.mp h, ?_, ?_⟩
      · intro b h
        cases b using Fin.cases with
        | zero => exact False.elim (h rfl)
        | succ i => exact ⟨i, rfl⟩
      · intro g
        simp only [finList, List.finRange_succ, List.map_cons, sumList_cons, List.map_map,
          Function.comp_def, Nat.add_comm, Nat.succ_sub_one]
    | succ a =>
      obtain ⟨f, hi, hr, hs⟩ := ih a
      cases m with
      | zero => exact Fin.elim0 a
      | succ n =>
        refine ⟨Fin.cases 0 (fun i => (f i).succ), ?_, ?_, ?_⟩
        · intro i j
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
          exact hi _ _
        · intro b hb
          cases b using Fin.cases with
          | zero => exact ⟨(0 : Fin (n + 1)), rfl⟩
          | succ b =>
            obtain ⟨i, he⟩ := hr b (fun h => hb (congrArg Fin.succ h))
            exact ⟨i.succ, congrArg Fin.succ he⟩
        · intro g
          have h := hs (fun i => g i.succ)
          simp only [Nat.succ_sub_one, finList] at h ⊢
          rw [List.finRange_succ (n := n + 1)]
          conv => lhs; rw [List.finRange_succ (n := n)]
          simp only [List.map_cons, sumList_cons, List.map_map, Function.comp_def, Fin.cases_zero,
            Fin.cases_succ, Nat.add_assoc]
          exact congrArg (g 0 + ·) h

/-- Delete an incident row and column and track a designated family of
    surviving rows and columns, including their degrees. -/
private theorem delete_tracking {m t : Nat} (M : Fin m → Fin m → Bool)
    (h : IsK22Free M) (a b : Fin m) (hab : M a b = true)
    (r c : Fin t → Fin m) (hr : ∀ i, r i ≠ a) (hc : ∀ i, c i ≠ b) :
    ∃ N : Fin (m - 1) → Fin (m - 1) → Bool, IsK22Free N ∧
      totalOnes N + rowDeg M a + colDeg M b = totalOnes M + 1 ∧
      ∃ u v : Fin t → Fin (m - 1),
        (∀ i j, N (u i) (v j) = M (r i) (c j)) ∧
        (∀ i, rowDeg N (u i) + (if M (r i) b then 1 else 0) = rowDeg M (r i)) ∧
        (∀ j, colDeg N (v j) + (if M a (c j) then 1 else 0) = colDeg M (c j)) := by
  obtain ⟨f, hi, hf, hs⟩ := fin_skip a
  obtain ⟨g, hj, hg, ht⟩ := fin_skip b
  let A := fun i j => M (f i) j
  let N := fun i j => A i (g j)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i j x y hij hxy
    exact h (f i) (f j) (g x) (g y) (fun e => hij (hi _ _ e)) (fun e => hxy (hj _ _ e))
  · have h₁ : totalOnes A + rowDeg M a = totalOnes M := hs (rowDeg M)
    have h₂ : totalOnes (transpose N) + colDeg A b = totalOnes (transpose A) := ht (colDeg A)
    rw [totalOnes_transpose, totalOnes_transpose] at h₂
    have h₃ : colDeg A b + (if M a b then 1 else 0) = colDeg M b :=
      hs (fun i => if M i b then 1 else 0)
    simp only [hab, ↓reduceIte] at h₃
    omega
  · let u := fun i => Classical.choose (hf _ (hr i))
    let v := fun i => Classical.choose (hg _ (hc i))
    have hu (i) : f (u i) = r i := Classical.choose_spec (hf _ (hr i))
    have hv (j) : g (v j) = c j := Classical.choose_spec (hg _ (hc j))
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro i j
      change M (f (u i)) (g (v j)) = _
      rw [hu, hv]
    · intro i
      rw [← hu i]
      exact ht (fun j => if M (f (u i)) j then 1 else 0)
    · intro j
      rw [← hv j]
      exact hs (fun i => if M i (g (v j)) then 1 else 0)

/-- Removing an induced matching of t pairs of degree p costs t(2p−1) ones. -/
private theorem delete_matching {m p t : Nat} (M : Fin m → Fin m → Bool)
    (h : IsK22Free M) (r c : Fin t → Fin m)
    (hd : ∀ i j, M (r i) (c j) = true ↔ i = j)
    (hr : ∀ i, rowDeg M (r i) = p) (hc : ∀ j, colDeg M (c j) = p) :
    ∃ N : Fin (m - t) → Fin (m - t) → Bool, IsK22Free N ∧
      totalOnes N + t * (2 * p) = totalOnes M + t := by
  induction t generalizing m with
  | zero => exact ⟨M, h, by simp⟩
  | succ t ih =>
    have h₀ := (hd 0 0).mpr rfl
    have h₁ (i : Fin t) : M (r i.succ) (c 0) = false := by
      exact Bool.eq_false_iff.mpr (fun e => Fin.succ_ne_zero _ ((hd _ _).mp e))
    have h₂ (j : Fin t) : M (r 0) (c j.succ) = false := by
      exact Bool.eq_false_iff.mpr (fun e => Fin.succ_ne_zero _ ((hd _ _).mp e).symm)
    obtain ⟨A, ha, he, u, v, huv, hu, hv⟩ := delete_tracking M h (r 0) (c 0) h₀
      (fun i : Fin t => r i.succ) (fun i => c i.succ)
      (fun i e => by have := h₁ i; rw [e, h₀] at this; contradiction)
      (fun j e => by have := h₂ j; rw [e, h₀] at this; contradiction)
    have ha₁ (i j) : A (u i) (v j) = true ↔ i = j := by rw [huv, hd, Fin.succ_inj]
    have ha₂ (i) : rowDeg A (u i) = p := by simpa [h₁, hr] using hu i
    have ha₃ (j) : colDeg A (v j) = p := by simpa [h₂, hc] using hv j
    obtain ⟨N, hn, hs⟩ := ih A ha u v ha₁ ha₂ ha₃
    rw [show m - (t + 1) = m - 1 - t by omega]
    refine ⟨N, hn, ?_⟩
    rw [hr, hc] at he
    rw [Nat.succ_mul]
    omega

/-- In the first truncation delete the vertical line x = 0 and the origin.
    Lines y = ix and their slope points form an induced matching of degree p.
    Delete its first t pairs for any t ≤ p. -/
private theorem pencil_truncation (p : Nat) (hp : IsPrimeNat p) (t : Nat) (ht : t ≤ p) :
    ∃ M : Fin (p * p + p - 1 - t) → Fin (p * p + p - 1 - t) → Bool,
      IsK22Free M ∧ totalOnes M + t * (2 * p) + 3 * p = (p + 1) * (p * p + p) + t := by
  have hp2 := hp.1
  have hpos : 0 < p := by omega
  have hs := Nat.mul_pos hpos hpos
  let a : Fin (p * p + p) := ⟨p * p, by omega⟩
  let b : Fin (p * p + p) := ⟨0, by omega⟩
  have hlt : p * p < p * p + p := by omega
  have hab : pg2Trunc p a b = true := by simp [pg2Trunc, pg2Inc, a, b, hs, hlt]
  have hdeg (i : Fin (p * p + p)) : rowDeg (pg2Trunc p) i +
      (if pg2Inc p i.castSucc (Fin.last (p * p + p)) then 1 else 0) = p + 1 :=
    (sumList_fin_last (fun j => if pg2Inc p i.castSucc j then 1 else 0)).trans
      (pg2_row_deg_eq p hpos _)
  have hge : ¬ p * p + p < p * p := by omega
  have ha : rowDeg (pg2Trunc p) a = p := by
    simpa [pg2Inc, a, hlt, hge] using hdeg a
  have hb : colDeg (pg2Trunc p) b = p + 1 := by
    have he : colDeg (pg2Trunc p) b = rowDeg (pg2Trunc p) b := by
      unfold colDeg rowDeg
      apply congrArg (fun f => countBool f (finList (p * p + p)))
      funext i
      by_cases hi : i.val < p * p <;>
        simp [pg2Trunc, pg2Inc, b, hs, hi, i.isLt, BEq.comm]
    rw [he]
    simpa [pg2Inc, b, hs, hge] using hdeg b
  have him (i : Fin t) : i.val * p < p * p :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le i.isLt ht) hpos
  let r := fun i : Fin t => (⟨i.val * p, by have := him i; omega⟩ : Fin (p * p + p))
  let c := fun i : Fin t => (⟨p * p + i.val, by omega⟩ : Fin (p * p + p))
  have hr (i) : (r i).val < p * p := him i
  have hc (i) : ¬ (c i).val < p * p := by dsimp [c]; omega
  obtain ⟨A, hA, he, u, v, huv, hu, hv⟩ := delete_tracking (pg2Trunc p)
    (pg2Trunc_isK22Free p hp) a b hab r c
    (fun i e => (Nat.ne_of_lt (hr i)) (congrArg Fin.val e))
    (fun i e => by have h := hc i; rw [e] at h; exact h hs)
  have hmatch (i j) : A (u i) (v j) = true ↔ i = j := by
    rw [huv]
    simp only [pg2Trunc, pg2Inc, Fin.val_castSucc, hr, hc, (c j).isLt, ↓reduceIte]
    change (p * p + j.val - p * p == i.val * p / p) = true ↔ i = j
    rw [beq_iff_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hpos, eq_comm, Fin.ext_iff]
  have hrow (i) : rowDeg A (u i) = p := by
    have hm : pg2Trunc p (r i) b = true := by
      simp [pg2Trunc, pg2Inc, hr, b, hs, show (r i).val % p = 0 from Nat.mul_mod_left _ _]
    have hd : rowDeg (pg2Trunc p) (r i) = p + 1 := by
      simpa [pg2Inc, hr, hge] using hdeg (r i)
    simpa [hm, hd] using hu i
  have hcol (j) : colDeg A (v j) = p := by
    have hm : pg2Trunc p a (c j) = false := by
      simp [pg2Trunc, pg2Inc, a, hlt, hc, (c j).isLt]
    have hd : rowDeg (pg2Trunc p) (c j) = p := by
      simpa [pg2Inc, hc, (c j).isLt, hge] using hdeg (c j)
    have heq : colDeg (pg2Trunc p) (c j) = rowDeg (pg2Trunc p) (c j) := by
      unfold colDeg rowDeg
      apply congrArg (fun f => countBool f (finList (p * p + p)))
      funext i
      simp [pg2Trunc, pg2Inc, hc, i.isLt, (c j).isLt, BEq.comm]
    simpa [hm, heq, hd] using hv j
  obtain ⟨M, hm, htot⟩ := delete_matching A hA u v hmatch hrow hcol
  refine ⟨M, hm, ?_⟩
  rw [ha, hb, pg2Trunc_ones_eq p hpos] at he
  omega

/-- Delete a pencil of d−1 lines and a transversal, together with the pencil
    centre and its d−1 intersections with the transversal. For d = 2, use
    the origin as the centre. There are 3d−3 common incidences. -/
theorem pg2PencilTrunc_witness (p : Nat) (hp : IsPrimeNat p) (d : Nat)
    (hd : 2 ≤ d) (hle : d ≤ p + 2) :
    ∃ M : Fin (p * p + p + 1 - d) → Fin (p * p + p + 1 - d) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p + 1 - d) -
        (d * (p + 1) - (3 * d - 3)) := by
  have hp2 := hp.1
  have hpp := Nat.mul_le_mul hp2 hp2
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 2 := ⟨d - 2, by omega⟩
  have htp := Nat.mul_le_mul_left t hp2
  obtain ⟨M, hm, he⟩ := pencil_truncation p hp t (by omega)
  rw [show p * p + p + 1 - (t + 2) = p * p + p - 1 - t by omega]
  refine ⟨M, hm, ?_⟩
  have ht : (p + 1) * (p * p + p - 1 - t) + (p + 1) * (t + 1) = (p + 1) * (p * p + p) := by
    rw [← Nat.mul_add, show p * p + p - 1 - t + (t + 1) = p * p + p by omega]
  rw [Nat.mul_comm (p + 1) (t + 1), Nat.succ_mul t, Nat.mul_succ t p] at ht
  rw [Nat.mul_left_comm t 2 p] at he
  rw [Nat.add_mul t 2, Nat.mul_succ t p]
  omega

/-- The chosen three lines and three points share six incidences. -/
theorem pg2TripleTrunc_witness (p : Nat) (hp : IsPrimeNat p) :
    ∃ M : Fin (p * p + p - 2) → Fin (p * p + p - 2) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 2) - (3 * p - 3) := by
  have := hp.1
  have h := pg2PencilTrunc_witness p hp 3 (by decide) (by omega)
  rw [show p * p + p + 1 - 3 = p * p + p - 2 by omega,
    show 3 * (p + 1) - (3 * 3 - 3) = 3 * p - 3 by omega] at h
  exact h

/-- The chosen four lines and four points share nine incidences. -/
theorem pg2QuadrupleTrunc_witness (p : Nat) (hp : IsPrimeNat p) :
    ∃ M : Fin (p * p + p - 3) → Fin (p * p + p - 3) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 3) - (4 * p - 5) := by
  have := hp.1
  have h := pg2PencilTrunc_witness p hp 4 (by decide) (by omega)
  rw [show p * p + p + 1 - 4 = p * p + p - 3 by omega,
    show 4 * (p + 1) - (3 * 4 - 3) = 4 * p - 5 by omega] at h
  exact h

/-! ## Section 14: Exact square values through four deletions -/

/-- The triangle deletion attains the upper bound for every prime order. -/
theorem zarankiewicz_k22_prime_triple_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p - 2) → Fin (p * p + p - 2) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 2) - (3 * p - 3)) ∧
    (∀ M : Fin (p * p + p - 2) → Fin (p * p + p - 2) → Bool,
      IsK22Free M → totalOnes M ≤ (p + 1) * (p * p + p - 2) - (3 * p - 3)) :=
  ⟨pg2TripleTrunc_witness p hp, triple_truncated_projective_upper_bound p hp.1⟩

/-- Three concurrent lines and a transversal attain the four-deletion bound. -/
theorem zarankiewicz_k22_prime_quadruple_truncated_exact (p : Nat) (hp : IsPrimeNat p) :
    (∃ M : Fin (p * p + p - 3) → Fin (p * p + p - 3) → Bool,
      IsK22Free M ∧ totalOnes M = (p + 1) * (p * p + p - 3) - (4 * p - 5)) ∧
    (∀ M : Fin (p * p + p - 3) → Fin (p * p + p - 3) → Bool,
      IsK22Free M → totalOnes M ≤ (p + 1) * (p * p + p - 3) - (4 * p - 5)) :=
  ⟨pg2QuadrupleTrunc_witness p hp, quadruple_truncated_projective_upper_bound p hp.1⟩

/-- A single formula for 0 ≤ d ≤ 4. The number of incidences among
    the deleted lines and points is respectively 0, 1, 3, 6, or 9. -/
theorem zarankiewicz_k22_prime_small_deletions_exact (p : Nat) (hp : IsPrimeNat p)
    (d : Nat) (hd : d ≤ 4) :
    let n := p * p + p + 1 - d
    let e := (p + 1) * n - (d * (p + 1) - max d (3 * d - 3))
    (∃ M : Fin n → Fin n → Bool, IsK22Free M ∧ totalOnes M = e) ∧
    (∀ M : Fin n → Fin n → Bool, IsK22Free M → totalOnes M ≤ e) := by
  dsimp only
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · rw [show 0 * (p + 1) - max 0 (3 * 0 - 3) = 0 by omega]
    exact zarankiewicz_k22_prime_exact p hp
  · rw [show 1 * (p + 1) - max 1 (3 * 1 - 3) = p by omega]
    exact zarankiewicz_k22_prime_truncated_exact p hp
  · rw [show 2 * (p + 1) - max 2 (3 * 2 - 3) = 2 * p - 1 by omega]
    exact zarankiewicz_k22_prime_double_truncated_exact p hp
  · rw [show 3 * (p + 1) - max 3 (3 * 3 - 3) = 3 * p - 3 by omega]
    exact zarankiewicz_k22_prime_triple_truncated_exact p hp
  · rw [show 4 * (p + 1) - max 4 (3 * 4 - 3) = 4 * p - 5 by omega]
    exact zarankiewicz_k22_prime_quadruple_truncated_exact p hp

end ZarankiewiczK22
