import P.NumberFieldHouses.SlopeTwoReduction.UseExt
import P.NumberFieldHouses.SlopeTwoReduction.ExpOneLeExp
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Module
open Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition.IdealBirationalCondition (houseLeB logBound_21)

theorem hcomapEqArithmetic : ArithmeticFlatCondition_8 := by
  intro hcomapEq hBEImpl F _ _ n hn
  obtain ⟨hL, coeffFinsupp_4, hLogIdentity_5, -, -⟩ := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F
  unfold Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25 Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logFinrank_3 at hLogIdentity_5
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have algebraMapInProof_150 : (finrank ℚ F : ℝ) * cfInProof F = Real.log |(discr F : ℝ)| := by
    unfold cfInProof; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (cfInProof F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, algebraMapInProof_150, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨derivationMvPolynomial_14, hIsIntegralEqBy_10, hInlIdentity_4⟩ := hBEImpl F I (fun _ => Real.exp (cfInProof F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hNormLeD, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hIsIntegralEqBy_10
  have hμ : 0 < finrankExp F := by linarith
  have hValueNonneg : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (hInlIdentity_4 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < finrankExp F * Real.exp (cfInProof F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * finrankExp F * Real.exp (cfInProof F) with hBdefImpl
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hL
    rw [hBdefImpl]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : varLocalHeight (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * finrankExp F) + cfInProof F) := by
    have h := logBound_21 (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (houseLeB (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, hBdefImpl, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hInlIdentity_4 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ hValueNonneg, fun x => hcomapEq F n δ x hNormLeD, ?_, ?_⟩
  · unfold logFinrank_4
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * finrankExp F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + cfInProof F)) :=
      mul_le_mul_of_nonneg_left hLogIdentity_5 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + cfInProof F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * cfInProof F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold logFinrank_4
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end Arithmetic.Flat
