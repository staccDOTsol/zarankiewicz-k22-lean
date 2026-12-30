import ZarankiewiczK22

open ZarankiewiczK22

namespace Statements

/- Fix the interpretation of the terms used in the bounds. -/

theorem sumList_eq_sum (xs : List Nat) : sumList xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumList, List.sum_cons, ih]

theorem finList_eq (n : Nat) : finList n = List.finRange n := rfl

theorem countBool_eq {α : Type} (f : α → Bool) (xs : List α) :
    countBool f xs = (xs.filter f).length := by
  unfold countBool
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [sumList, h, ih, Nat.add_comm]

theorem countRange_eq (n : Nat) (f : Nat → Bool) :
    countRange n f = ((List.range n).filter f).length :=
  countBool_eq f (List.range n)

theorem IsPrimeNat_iff (p : Nat) :
    IsPrimeNat p ↔ 2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := Iff.rfl

section Matrix

variable {m n : Nat} (M : Fin m → Fin n → Bool)

theorem IsK22Free_iff :
    IsK22Free M ↔ ¬ ∃ (i k : Fin m) (j l : Fin n),
      i ≠ k ∧ j ≠ l ∧ M i j = true ∧ M i l = true ∧ M k j = true ∧ M k l = true := by
  constructor
  · rintro h ⟨i, k, j, l, hi, hj, a, b, c, d⟩
    exact Bool.false_ne_true ((h i k j l hi hj a b c).symm.trans d)
  · intro h i k j l hi hj a b c
    exact Bool.eq_false_iff.mpr fun d => h ⟨i, k, j, l, hi, hj, a, b, c, d⟩

theorem rowDeg_eq (i : Fin m) :
    rowDeg M i = ((List.finRange n).filter (M i)).length :=
  countBool_eq (M i) (List.finRange n)

theorem colDeg_eq (j : Fin n) :
    colDeg M j = ((List.finRange m).filter (fun i => M i j)).length :=
  countBool_eq (fun i => M i j) (List.finRange m)

theorem totalOnes_eq :
    totalOnes M = ((List.finRange m).map (rowDeg M)).sum :=
  sumList_eq_sum _

theorem transpose_eq (j : Fin n) (i : Fin m) : transpose M j i = M i j := rfl

theorem rowPairCount_spec (i : Fin m) :
    rowPairCount M i = sumList ((List.finRange n).map fun j =>
      sumList ((List.finRange n).map fun l =>
        if j ≠ l && M i j && M i l then 1 else 0)) := rfl

theorem degOn_eq (rows : List (Fin m)) (j : Fin n) :
    degOn M rows j = (rows.filter (fun i => M i j)).length :=
  countBool_eq (fun i => M i j) rows

theorem rowExcess_eq (q : Nat) :
    rowExcess M q = ((List.finRange m).map fun i => rowDeg M i - (q + 1)).sum :=
  sumList_eq_sum _

end Matrix

/- The three index ranges encode affine coordinates, slopes and the vertical
   direction for points, and affine, vertical and infinite lines for rows. -/
theorem pg2Inc_eq (p : Nat) (line point : Fin (p * p + p + 1)) :
    let l := line.val
    let t := point.val
    pg2Inc p line point =
      if l < p * p then
        if t < p * p then t % p == (l / p * (t / p) + l % p) % p
        else if t < p * p + p then t - p * p == l / p
        else false
      else if l < p * p + p then
        if t < p * p then t / p == l - p * p
        else if t < p * p + p then false else true
      else if t < p * p then false else true := rfl

theorem pg2Trunc_eq (p : Nat) (i j : Fin (p * p + p)) :
    pg2Trunc p i j = pg2Inc p i.castSucc j.castSucc := rfl

/- A witness and an upper bound are separate obligations. Each statement
   below checks a README theorem directly against a fixed proposition. -/
def Witness (m n e : Nat) : Prop :=
  ∃ M : Fin m → Fin n → Bool, IsK22Free M ∧ totalOnes M = e

def Bound (m n e : Nat) : Prop :=
  ∀ M : Fin m → Fin n → Bool, IsK22Free M → totalOnes M ≤ e

def ExactAt (m n e : Nat) : Prop := Witness m n e ∧ Bound m n e

theorem nat_cauchy_schwarz :
    ∀ xs : List Nat, sumList xs * sumList xs ≤ xs.length * sumList (xs.map fun x => x * x) :=
  @ZarankiewiczK22.nat_cauchy_schwarz

theorem k22_free_double_count :
    ∀ {m n : Nat} (M : Fin m → Fin n → Bool), IsK22Free M →
      sumList ((finList m).map fun i => rowDeg M i * (rowDeg M i - 1)) ≤ n * (n - 1) :=
  @ZarankiewiczK22.k22_free_double_count

theorem kst_k22_upper_bound :
    ∀ {m n : Nat} (M : Fin m → Fin n → Bool), IsK22Free M →
      totalOnes M * (totalOnes M - m) ≤ m * (n * (n - 1)) :=
  @ZarankiewiczK22.kst_k22_upper_bound

theorem kst_k22_upper_bound_col :
    ∀ {m n : Nat} (M : Fin m → Fin n → Bool), IsK22Free M →
      totalOnes M * (totalOnes M - n) ≤ n * (m * (m - 1)) :=
  @ZarankiewiczK22.kst_k22_upper_bound_col

theorem reiman_projective_upper_bound :
    ∀ q : Nat,
      let n := q * q + q + 1
      Bound n n ((q + 1) * n) :=
  @ZarankiewiczK22.reiman_projective_upper_bound

theorem pg2_prime_is_k22_free :
    ∀ p : Nat, IsPrimeNat p → IsK22Free (pg2Inc p) :=
  @ZarankiewiczK22.pg2_prime_is_k22_free

theorem pg2_row_deg_eq :
    ∀ p : Nat, 0 < p → ∀ i : Fin (p * p + p + 1), rowDeg (pg2Inc p) i = p + 1 :=
  @ZarankiewiczK22.pg2_row_deg_eq

theorem pg2_ones_eq :
    ∀ p : Nat, 0 < p → totalOnes (pg2Inc p) = (p + 1) * (p * p + p + 1) :=
  @ZarankiewiczK22.pg2_ones_eq

theorem zarankiewicz_k22_prime_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p + 1
      ExactAt n n ((p + 1) * n) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_exact

theorem pg2_kst_tight :
    ∀ p : Nat, 0 < p →
      let n := p * p + p + 1
      let e := totalOnes (pg2Inc p)
      e * (e - n) = n * (n * (n - 1)) :=
  @ZarankiewiczK22.pg2_kst_tight

theorem truncated_projective_upper_bound :
    ∀ q : Nat,
      let n := q * q + q
      Bound n n ((q + 1) * n - q) :=
  @ZarankiewiczK22.truncated_projective_upper_bound

theorem zarankiewicz_k22_prime_truncated_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p
      ExactAt n n ((p + 1) * n - p) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_truncated_exact

theorem k22_discrete_column_bound :
    ∀ {m n : Nat} (q : Nat) (M : Fin m → Fin n → Bool), IsK22Free M →
      2 * q * totalOnes M + m ≤ m * m + n * (q * (q + 1)) :=
  @ZarankiewiczK22.k22_discrete_column_bound

theorem asymmetric_projective_bound :
    ∀ q m s : Nat, m + s = q * q + q + 1 →
      ∀ M : Fin m → Fin (q * q + q + 1) → Bool, IsK22Free M →
        2 * q * totalOnes M ≤ 2 * q * ((q + 1) * m) + s * (s - 1) :=
  @ZarankiewiczK22.asymmetric_projective_bound

theorem asymmetric_projective_upper_bound :
    ∀ q m s : Nat, m + s = q * q + q + 1 → s * (s - 1) < 2 * q →
      Bound m (q * q + q + 1) ((q + 1) * m) :=
  @ZarankiewiczK22.asymmetric_projective_upper_bound

theorem zarankiewicz_k22_prime_line_deletions_exact :
    ∀ p : Nat, IsPrimeNat p → ∀ m s : Nat, m + s = p * p + p + 1 → s * (s - 1) < 2 * p →
      ExactAt m (p * p + p + 1) ((p + 1) * m) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_line_deletions_exact

theorem zarankiewicz_k22_prime_asymmetric_exact :
    ∀ p : Nat, IsPrimeNat p →
      let m := p * p + p
      ExactAt m (m + 1) ((p + 1) * m) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_asymmetric_exact

theorem double_truncated_projective_upper_bound :
    ∀ q : Nat, 2 ≤ q →
      let n := q * q + q - 1
      Bound n n ((q + 1) * n - (2 * q - 1)) :=
  @ZarankiewiczK22.double_truncated_projective_upper_bound

theorem pg2DoubleTrunc_witness :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p - 1
      Witness n n ((p + 1) * n - (2 * p - 1)) :=
  @ZarankiewiczK22.pg2DoubleTrunc_witness

theorem zarankiewicz_k22_prime_double_truncated_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p - 1
      ExactAt n n ((p + 1) * n - (2 * p - 1)) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_double_truncated_exact

theorem k22_near_square_bound :
    ∀ (q t b : Nat) {m n : Nat}, n = q * q + t →
      q * q + t * t + t ≤ 2 * (q * t) + q + 2 * b →
      b * (b + 1) < 2 * t → q * t + b ≤ m → Bound m n (q * m + (q * t + b)) :=
  @ZarankiewiczK22.k22_near_square_bound

theorem zarankiewicz_k22_prime_mixed_family_exact :
    ∀ p : Nat, IsPrimeNat p → ∀ m : Nat, p * p ≤ m → m ≤ p * p + p →
      ExactAt m (p * p + p) (p * m + p * p) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_mixed_family_exact

theorem zarankiewicz_k22_prime_mixed_truncated_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p
      ExactAt (n - 1) n ((p + 1) * (n - 1) - (p - 1)) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_mixed_truncated_exact

theorem triple_truncated_projective_upper_bound :
    ∀ q : Nat, 2 ≤ q →
      let n := q * q + q - 2
      Bound n n ((q + 1) * n - (3 * q - 3)) :=
  @ZarankiewiczK22.triple_truncated_projective_upper_bound

theorem zarankiewicz_k22_prime_triple_truncated_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p - 2
      ExactAt n n ((p + 1) * n - (3 * p - 3)) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_triple_truncated_exact

theorem quadruple_truncated_projective_upper_bound :
    ∀ q : Nat, 2 ≤ q →
      let n := q * q + q - 3
      Bound n n ((q + 1) * n - (4 * q - 5)) :=
  @ZarankiewiczK22.quadruple_truncated_projective_upper_bound

theorem zarankiewicz_k22_prime_quadruple_truncated_exact :
    ∀ p : Nat, IsPrimeNat p →
      let n := p * p + p - 3
      ExactAt n n ((p + 1) * n - (4 * p - 5)) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_quadruple_truncated_exact

theorem zarankiewicz_k22_prime_small_deletions_exact :
    ∀ p : Nat, IsPrimeNat p → ∀ d : Nat, d ≤ 4 →
      let n := p * p + p + 1 - d
      ExactAt n n ((p + 1) * n - (d * (p + 1) - max d (3 * d - 3))) :=
  @ZarankiewiczK22.zarankiewicz_k22_prime_small_deletions_exact

theorem pg2PencilTrunc_witness :
    ∀ p : Nat, IsPrimeNat p → ∀ d : Nat, 2 ≤ d → d ≤ p + 2 →
      let n := p * p + p + 1 - d
      Witness n n ((p + 1) * n - (d * (p + 1) - (3 * d - 3))) :=
  @ZarankiewiczK22.pg2PencilTrunc_witness

end Statements
