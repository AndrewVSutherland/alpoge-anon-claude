module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cardEqGenus :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (Fintype.card R.cardCharZero : ℝ) ≤ R.Z ∧ R.cardSubalgebra ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨8, fun subalgebraInProof R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hClosedBallMembership : 0 ≤ subalgebraInProof.x ^ a := Real.rpow_nonneg hx0.le _
  have varsX : subalgebraInProof.x ^ a ≤ subalgebraInProof.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpowImpl : 8 * subalgebraInProof.x ^ (a + 3) ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
    have h1 : subalgebraInProof.x ^ (4 * (a + 30)) = subalgebraInProof.x ^ (a + 3) * subalgebraInProof.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : subalgebraInProof.x ^ (1 : ℝ) ≤ subalgebraInProof.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ subalgebraInProof.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have hq0Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have realInProof_66 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ subalgebraInProof.x := hx
      _ = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.hSubalgebraBound_2
  have hLogEqLogNonneg_17 : (2 : ℝ) ≤ Real.log R.q₀ := by
    have h8Impl : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) realInProof_66
    linarith
  have hValuationBoundEqUnfold : 0 < R.valuationBound_2 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8) (by exact_mod_cast R.hValuePos_9)
  have hYInProof : R.valuationBound_2 ≤ 1 / 10 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    have : subalgebraInProof.η / R.M₀ ≤ subalgebraInProof.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le subalgebraInProof.hPowBound_8) (by exact_mod_cast R.hValuePos_9)
    linarith [subalgebraInProof.hLe_3]
  have hpc : (R.evalIdentity_12 : ℝ) ≤ 3 * R.shiftLastCoord := logLeMul_3 hValuationBoundEqUnfold hYInProof (by simpa [SubalgebraGamPrimitiveElementData.shiftLastCoord] using hLogEqLogNonneg_17)
  have hsh : R.shiftLastCoord = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.cardCharZero : ℝ) = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.cardCharZero : ℝ) ≤ 4 * subalgebraInProof.x ^ a * R.q₀ := by
    rw [hcard]
    have hContinuousWithinAtIdentity : (R.evalIdentity_12 : ℝ) ≤ 3 * R.q₀ := by linarith
    have hEvalIdentityEqCastNonneg : (0 : ℝ) ≤ R.evalIdentity_12 := Nat.cast_nonneg _
    have h1 : (subalgebraInProof.N : ℝ) + subalgebraInProof.I * R.evalIdentity_12 ≤ subalgebraInProof.x ^ a + subalgebraInProof.x ^ a * (3 * R.q₀) :=
      add_le_add subalgebraInProof.expBound_3 (mul_le_mul subalgebraInProof.bMembership_3 hContinuousWithinAtIdentity hEvalIdentityEqCastNonneg hClosedBallMembership)
    nlinarith [mul_le_mul_of_nonneg_left hq0Impl hClosedBallMembership]
  have hZImpl : subalgebraInProof.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hq0Impl (by omega)
    have := R.hCardLeZ
    have hxp : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have hCoeffNeEqCOfNatDegreeEqZero : (0 : ℝ) ≤ R.q₀ := by linarith
  have hValueNonneg_132 : 0 ≤ subalgebraInProof.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * subalgebraInProof.x ^ a * R.q₀ ≤ subalgebraInProof.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right varsX hCoeffNeEqCOfNatDegreeEqZero, mul_le_mul_of_nonneg_right hpowImpl hCoeffNeEqCOfNatDegreeEqZero,
      mul_nonneg hValueNonneg_132 hCoeffNeEqCOfNatDegreeEqZero]
  have hd : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.x := by
    have hdc : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.w.algebraMapInProof := subalgebraInProof.w.algebraMapInProof_5.finrankPos
    have hclImpl := subalgebraInProof.isDedekindDomainNeIsIntegral.algebraMapLeS
    have hLogLeLx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 subalgebraInProof.w.algebraMapInProof with h1 | h1
    · have : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.w.algebraMapInProof ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : subalgebraInProof.x ^ (a + 3) = subalgebraInProof.x ^ a * subalgebraInProof.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast subalgebraInProof.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.cardCharZero := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := Nat.cast_nonneg _
  have hLqNonneg : 0 ≤ Real.log subalgebraInProof.q := le_trans (sq_nonneg _) subalgebraInProof.hPowLeLog
  have h4 : 0 ≤ 4 * subalgebraInProof.x ^ a * R.q₀ := by positivity
  have hH : R.cardSubalgebra ≤ 4 * subalgebraInProof.x ^ a * R.q₀ * subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) := by
    unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
    exact mul_le_mul (mul_le_mul hP hd hd0Impl h4) subalgebraInProof.logBound_14 hLqNonneg (mul_nonneg h4 hx0.le)
  have h8Impl : 4 * subalgebraInProof.x ^ a * R.q₀ * subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) = 8 * subalgebraInProof.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right hpowImpl hCoeffNeEqCOfNatDegreeEqZero]

end ArtinLSeries.NEqNumLeTheory
