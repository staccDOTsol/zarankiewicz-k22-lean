/-
Zarankiewicz Problem z(m, n; 2, 2): Exact K22-Free 0-1 Matrix Bounds
and Infinite Prime Projective-Plane Tightness Family in Zero-Import Lean 4.

Authors: Jarett Dunn (@staccoverflow)
Support independent formalization work (one-time or monthly):
https://github.com/sponsors/staccDOTsol

This file is completely self-contained (zero imports, zero sorry, zero admit,
zero native_decide, zero bv_decide, strict `-DautoImplicit=false`).

Main theorems:
1. `nat_cauchy_schwarz`:
     For any list of natural numbers `xs`, `(xs.sum)^2 <= xs.length * (xs.map (fun x => x*x)).sum`.
2. `k22_free_double_count`:
     For any `m n : Nat` and any `K_{2,2}`-free `m x n` Boolean matrix `M`,
     `∑_{i < m} d_i * (d_i - 1) <= n * (n - 1)`, where `d_i` is the number of `1`s in row `i`.
3. `kst_k22_upper_bound` and `kst_k22_upper_bound_col`:
     For any `m n : Nat` and any `K_{2,2}`-free `m x n` Boolean matrix `M` with `e` ones,
     `e * (e - m) <= m * n * (n - 1)` and `e * (e - n) <= n * m * (m - 1)`.
4. `reiman_projective_upper_bound`:
     For ALL `q : Nat`, any `K_{2,2}`-free `(q^2 + q + 1) x (q^2 + q + 1)` Boolean matrix
     has at most `(q + 1) * (q^2 + q + 1)` ones.
5. `pg2_prime_is_k22_free` and `pg2_prime_ones_eq`:
     For ALL primes `p : Nat`, the explicit projective plane `PG(2, p)` incidence matrix
     of size `(p^2 + p + 1) x (p^2 + p + 1)` is `K_{2,2}`-free and has EXACTLY
     `(p + 1) * (p^2 + p + 1)` ones.
6. `zarankiewicz_k22_prime_exact`:
     For ALL primes `p : Nat`, `z(p^2 + p + 1, p^2 + p + 1; 2, 2) = (p + 1) * (p^2 + p + 1)`.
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

/-! ## Section 6: Axiom Audit Helper (commented out for clean library) -/

end ZarankiewiczK22
