import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import P.DiophantineApplications.SuperellipticHeights.LogBound
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight

namespace Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition

open AbcStatement NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem affineHeightIdentity_15 (x : F) : IsogenyEstimates.affineHeightImpl x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := Corollaries.algebraMapIdentity_10 (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, IsogenyEstimates.affineHeightImpl, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem logFinrankEqLogarithmicRadical (x : F) : IsogenyEstimates.logFinrank_8 F x = logarithmicRadical x := by
  unfold IsogenyEstimates.logFinrank_8 IsogenyEstimates.heightOneSpectrumValuation_16 logarithmicRadical
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def arithmeticInProof_91 (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem leSelfPowTwoPowPosLe (D : ℕ) : 2 ≤ arithmeticInProof_91 D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem affineHeightLeFinrank {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    IsogenyEstimates.affineHeightImpl t ≤ arithmeticInProof_91 D * (finrank ℚ F : ℝ) ^ 1 * (1 + IsogenyEstimates.logFinrank_8 F t + IsogenyEstimates.logNumberField_2 F) := by
  have h : RelativeInequalityAt (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    Arithmetic.explicitRelativeAbc _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ arithmeticInProof_91 D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ arithmeticInProof_91 D := by exact_mod_cast leSelfPowTwoPowPosLe D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ logarithmicRadical t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * IsogenyEstimates.logNumberField_2 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [affineHeightIdentity_15, logFinrankEqLogarithmicRadical, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + logarithmicRadical t))
    (by linarith : (0 : ℝ) ≤ arithmeticInProof_91 D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition
