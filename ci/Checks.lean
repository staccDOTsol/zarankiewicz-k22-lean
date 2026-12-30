import ci.Statements

/- Regression cases from the three proof records. Use concrete dimensions
   and counts so each application checks the claimed value by reduction. -/
open ZarankiewiczK22
open Statements (ExactAt)
namespace Checks

private theorem prime_of_residues (p : Nat) (hp : 2 ≤ p)
    (h : ∀ x y : Fin p, (x.val * y.val) % p = 0 → x.val = 0 ∨ y.val = 0) :
    IsPrimeNat p := by
  refine ⟨hp, ?_⟩
  intro a b hab
  have hm := Nat.mod_eq_zero_of_dvd hab
  rw [Nat.mul_mod] at hm
  have hpos : 0 < p := by omega
  exact (h ⟨a % p, Nat.mod_lt _ hpos⟩ ⟨b % p, Nat.mod_lt _ hpos⟩ hm).imp
    Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero

private theorem hp2 : IsPrimeNat 2 := prime_of_residues 2 (by decide) (by decide)
private theorem hp3 : IsPrimeNat 3 := prime_of_residues 3 (by decide) (by decide)
private theorem hp5 : IsPrimeNat 5 := prime_of_residues 5 (by decide) (by decide)
private theorem hp7 : IsPrimeNat 7 := prime_of_residues 7 (by decide) (by decide)

-- V1 and V2 use the individual truncation and line deletion theorems.
theorem exact_truncated_3 : ExactAt 12 12 45 := zarankiewicz_k22_prime_truncated_exact 3 hp3
theorem exact_double_2 : ExactAt 5 5 12 := zarankiewicz_k22_prime_double_truncated_exact 2 hp2
theorem exact_double_3 : ExactAt 11 11 39 := zarankiewicz_k22_prime_double_truncated_exact 3 hp3
theorem exact_double_5 : ExactAt 29 29 165 := zarankiewicz_k22_prime_double_truncated_exact 5 hp5
theorem exact_asymmetric_3 : ExactAt 12 13 48 := zarankiewicz_k22_prime_asymmetric_exact 3 hp3
theorem exact_lines_5 : ExactAt 28 31 168 :=
  zarankiewicz_k22_prime_line_deletions_exact 5 hp5 28 3 rfl (by decide)

-- V3 uses the combined theorem for every d in [0,4], then the mixed
-- family for every m in [p²,p²+p], including both endpoints.

theorem exact_square_2_0 : ExactAt 7 7 21 :=
  zarankiewicz_k22_prime_small_deletions_exact 2 hp2 0 (by decide)
theorem exact_square_2_1 : ExactAt 6 6 16 :=
  zarankiewicz_k22_prime_small_deletions_exact 2 hp2 1 (by decide)
theorem exact_square_2_2 : ExactAt 5 5 12 :=
  zarankiewicz_k22_prime_small_deletions_exact 2 hp2 2 (by decide)
theorem exact_square_2_3 : ExactAt 4 4 9 :=
  zarankiewicz_k22_prime_small_deletions_exact 2 hp2 3 (by decide)
theorem exact_square_2_4 : ExactAt 3 3 6 :=
  zarankiewicz_k22_prime_small_deletions_exact 2 hp2 4 (by decide)
theorem exact_mixed_2_4 : ExactAt 4 6 12 :=
  zarankiewicz_k22_prime_mixed_family_exact 2 hp2 4 (by decide) (by decide)
theorem exact_mixed_2_5 : ExactAt 5 6 14 :=
  zarankiewicz_k22_prime_mixed_family_exact 2 hp2 5 (by decide) (by decide)
theorem exact_mixed_2_6 : ExactAt 6 6 16 :=
  zarankiewicz_k22_prime_mixed_family_exact 2 hp2 6 (by decide) (by decide)

theorem exact_square_3_0 : ExactAt 13 13 52 :=
  zarankiewicz_k22_prime_small_deletions_exact 3 hp3 0 (by decide)
theorem exact_square_3_1 : ExactAt 12 12 45 :=
  zarankiewicz_k22_prime_small_deletions_exact 3 hp3 1 (by decide)
theorem exact_square_3_2 : ExactAt 11 11 39 :=
  zarankiewicz_k22_prime_small_deletions_exact 3 hp3 2 (by decide)
theorem exact_square_3_3 : ExactAt 10 10 34 :=
  zarankiewicz_k22_prime_small_deletions_exact 3 hp3 3 (by decide)
theorem exact_square_3_4 : ExactAt 9 9 29 :=
  zarankiewicz_k22_prime_small_deletions_exact 3 hp3 4 (by decide)
theorem exact_mixed_3_9 : ExactAt 9 12 36 :=
  zarankiewicz_k22_prime_mixed_family_exact 3 hp3 9 (by decide) (by decide)
theorem exact_mixed_3_10 : ExactAt 10 12 39 :=
  zarankiewicz_k22_prime_mixed_family_exact 3 hp3 10 (by decide) (by decide)
theorem exact_mixed_3_11 : ExactAt 11 12 42 :=
  zarankiewicz_k22_prime_mixed_family_exact 3 hp3 11 (by decide) (by decide)
theorem exact_mixed_3_12 : ExactAt 12 12 45 :=
  zarankiewicz_k22_prime_mixed_family_exact 3 hp3 12 (by decide) (by decide)

theorem exact_square_5_0 : ExactAt 31 31 186 :=
  zarankiewicz_k22_prime_small_deletions_exact 5 hp5 0 (by decide)
theorem exact_square_5_1 : ExactAt 30 30 175 :=
  zarankiewicz_k22_prime_small_deletions_exact 5 hp5 1 (by decide)
theorem exact_square_5_2 : ExactAt 29 29 165 :=
  zarankiewicz_k22_prime_small_deletions_exact 5 hp5 2 (by decide)
theorem exact_square_5_3 : ExactAt 28 28 156 :=
  zarankiewicz_k22_prime_small_deletions_exact 5 hp5 3 (by decide)
theorem exact_square_5_4 : ExactAt 27 27 147 :=
  zarankiewicz_k22_prime_small_deletions_exact 5 hp5 4 (by decide)
theorem exact_mixed_5_25 : ExactAt 25 30 150 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 25 (by decide) (by decide)
theorem exact_mixed_5_26 : ExactAt 26 30 155 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 26 (by decide) (by decide)
theorem exact_mixed_5_27 : ExactAt 27 30 160 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 27 (by decide) (by decide)
theorem exact_mixed_5_28 : ExactAt 28 30 165 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 28 (by decide) (by decide)
theorem exact_mixed_5_29 : ExactAt 29 30 170 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 29 (by decide) (by decide)
theorem exact_mixed_5_30 : ExactAt 30 30 175 :=
  zarankiewicz_k22_prime_mixed_family_exact 5 hp5 30 (by decide) (by decide)

theorem exact_square_7_0 : ExactAt 57 57 456 :=
  zarankiewicz_k22_prime_small_deletions_exact 7 hp7 0 (by decide)
theorem exact_square_7_1 : ExactAt 56 56 441 :=
  zarankiewicz_k22_prime_small_deletions_exact 7 hp7 1 (by decide)
theorem exact_square_7_2 : ExactAt 55 55 427 :=
  zarankiewicz_k22_prime_small_deletions_exact 7 hp7 2 (by decide)
theorem exact_square_7_3 : ExactAt 54 54 414 :=
  zarankiewicz_k22_prime_small_deletions_exact 7 hp7 3 (by decide)
theorem exact_square_7_4 : ExactAt 53 53 401 :=
  zarankiewicz_k22_prime_small_deletions_exact 7 hp7 4 (by decide)
theorem exact_mixed_7_49 : ExactAt 49 56 392 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 49 (by decide) (by decide)
theorem exact_mixed_7_50 : ExactAt 50 56 399 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 50 (by decide) (by decide)
theorem exact_mixed_7_51 : ExactAt 51 56 406 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 51 (by decide) (by decide)
theorem exact_mixed_7_52 : ExactAt 52 56 413 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 52 (by decide) (by decide)
theorem exact_mixed_7_53 : ExactAt 53 56 420 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 53 (by decide) (by decide)
theorem exact_mixed_7_54 : ExactAt 54 56 427 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 54 (by decide) (by decide)
theorem exact_mixed_7_55 : ExactAt 55 56 434 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 55 (by decide) (by decide)
theorem exact_mixed_7_56 : ExactAt 56 56 441 :=
  zarankiewicz_k22_prime_mixed_family_exact 7 hp7 56 (by decide) (by decide)

-- Direct applications verify the three more specific V3 statements as well.
theorem exact_triple_3 : ExactAt 10 10 34 := zarankiewicz_k22_prime_triple_truncated_exact 3 hp3
theorem exact_quadruple_5 : ExactAt 27 27 147 :=
  zarankiewicz_k22_prime_quadruple_truncated_exact 5 hp5
theorem exact_rectangle_3 : ExactAt 11 12 42 := zarankiewicz_k22_prime_mixed_truncated_exact 3 hp3

-- One-sided claims, with no optimality assertion.
theorem witness_24 : ∃ M : Fin 24 → Fin 24 → Bool, IsK22Free M ∧ totalOnes M = 120 :=
  pg2PencilTrunc_witness 5 hp5 7 (by decide) (by decide)
theorem upper_17 : ∀ M : Fin 17 → Fin 17 → Bool, IsK22Free M → totalOnes M ≤ 74 :=
  quadruple_truncated_projective_upper_bound 4 (by decide)

-- These counts pass the older necessary conditions. On squares both
-- orientations of KST give the same inequality.
theorem compare_kst_12 : 46 * (46 - 12) ≤ 12 * (12 * (12 - 1)) := by decide
theorem compare_kst_11 : 40 * (40 - 11) ≤ 11 * (11 * (11 - 1)) := by decide
theorem compare_discrete_11 : 2 * 3 * 40 + 11 ≤ 11 * 11 + 11 * (3 * (3 + 1)) := by decide
theorem compare_kst_10 : 35 * (35 - 10) ≤ 10 * (10 * (10 - 1)) := by decide
theorem compare_discrete_10 : 2 * 3 * 35 + 10 = 10 * 10 + 10 * (3 * (3 + 1)) := by decide

end Checks
