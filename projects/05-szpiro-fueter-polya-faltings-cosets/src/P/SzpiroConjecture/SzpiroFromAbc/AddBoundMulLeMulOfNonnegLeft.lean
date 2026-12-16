module

public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

private lemma oneBound_379 (x k : ℤ) : 1 ≤ natAbsPrimeFactors x k := by
  unfold natAbsPrimeFactors
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma powBoundInProof_1884 (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (corollariesInProof_3 W : ℝ) ^ a ≤ (corollariesInProof_3 W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast oneBound_379 W.c₄ W.Δ) hab

private lemma logTameCondNonneg {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ logTameCond W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma addBound_507 {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem addBoundMulLeMulOfNonnegLeft : CorollariesCondition_233 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := addBound_507 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (powBoundInProof_1884 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := addBound_507 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (powBoundInProof_1884 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := addBound_507 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := addBound_507 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logTameCondNonneg W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := addBound_507 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logTameCondNonneg W)) le_rfl

end Corollaries
