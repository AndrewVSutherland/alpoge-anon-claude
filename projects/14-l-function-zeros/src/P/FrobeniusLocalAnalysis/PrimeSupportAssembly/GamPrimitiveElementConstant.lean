module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant6
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityEqDist
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant5
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.MatrixLeSubmoduleSubfield

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gamPrimitiveElementConstant (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      haveI := subalgebraInProof.neZeroInProof
      ∑ k, (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) - subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / 2 ≤
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := SInfEmptyIPosTheory.gamPrimitiveElementConstant_7 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := SInfEmptyIPosTheory.expIdentityEqDist (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinLSeries.IsLittleOConstIdAtTopIPosTheory.gamPrimitiveElementConstant_2 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (le_max_left _ _) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hx₃⟩ := h₃ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun subalgebraInProof R hx p hp X Xb hJImpl => ?_⟩
  have hSubalgebraEqLeTrans_3 : (16 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hxm) p hp X Xb hJImpl
  obtain ⟨hvol, hN⟩ := hx₂ subalgebraInProof R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X Xb hJImpl
  have hD := hx₃ subalgebraInProof R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X Xb hJImpl
  haveI := subalgebraInProof.neZeroInProof
  have hlip := ArtinLSeries.AbsNonposIffToExtTheory.subLeDist_3 (R.valuationSubringSubalgebra p.1)
    (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) (R.submoduleZMod_17 X) hvol
  rw [dist_comm] at hlip
  generalize hDd : dist (R.submoduleZMod_17 X)
    (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) = D at hD hlip
  generalize hNdImpl : dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o = N at hN hlip
  have hD0 : 0 ≤ D := hDd ▸ dist_nonneg
  have inlInr : 0 ≤ N := hNdImpl ▸ dist_nonneg
  have hxp : 0 < subalgebraInProof.x := by linarith
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hsIImpl : 0 < Real.sqrt subalgebraInProof.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ subalgebraInProof.a₀ := by
    by_contra h
    push_neg at h
    have : subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hsIImpl) (pow_pos hxp 4)
    linarith
  have hSubalgebraIdentity_43 : subalgebraInProof.x ^ (-25 : ℝ) = (subalgebraInProof.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e8 : subalgebraInProof.x ^ (-8 : ℝ) = (subalgebraInProof.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hSubalgebraIdentity_43] at hD
  rw [e8] at hS ⊢
  have hSubalgebraEqPowPos : 0 < subalgebraInProof.x ^ 25 := pow_pos hxp 25
  have hSubalgebraEqPowNonneg : 0 < subalgebraInProof.x ^ 8 := pow_pos hxp 8
  have hD2Impl : D ^ 2 * subalgebraInProof.x ^ 25 ≤ subalgebraInProof.I := by
    have := mul_le_mul_of_nonneg_right hD hSubalgebraEqPowPos.le
    rwa [mul_assoc, inv_mul_cancel₀ hSubalgebraEqPowPos.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ subalgebraInProof.a₀ ^ 2 * subalgebraInProof.I * subalgebraInProof.x ^ 8 := by
    have h1 := pow_le_pow_left₀ inlInr hN 2
    have h2 : (subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4) ^ 2 = subalgebraInProof.a₀ ^ 2 * subalgebraInProof.I * subalgebraInProof.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 17 ≤ (subalgebraInProof.I * subalgebraInProof.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 25 ≤ subalgebraInProof.I * (subalgebraInProof.a₀ ^ 2 * subalgebraInProof.I * subalgebraInProof.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 25 = (D ^ 2 * subalgebraInProof.x ^ 25) * N ^ 2 := by ring
        _ ≤ subalgebraInProof.I * N ^ 2 := mul_le_mul_of_nonneg_right hD2Impl (sq_nonneg _)
        _ ≤ subalgebraInProof.I * (subalgebraInProof.a₀ ^ 2 * subalgebraInProof.I * subalgebraInProof.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 17) * subalgebraInProof.x ^ 8 ≤ (subalgebraInProof.I * subalgebraInProof.a₀) ^ 2 * subalgebraInProof.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 17) * subalgebraInProof.x ^ 8 = D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 25 := by ring
        _ ≤ subalgebraInProof.I * (subalgebraInProof.a₀ ^ 2 * subalgebraInProof.I * subalgebraInProof.x ^ 8) := h4
        _ = (subalgebraInProof.I * subalgebraInProof.a₀) ^ 2 * subalgebraInProof.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 hSubalgebraEqPowNonneg
  have h6Impl : (D * N * (4 * subalgebraInProof.x ^ 8)) ^ 2 ≤ (subalgebraInProof.I * subalgebraInProof.a₀) ^ 2 := by
    have h7 : (D * N * (4 * subalgebraInProof.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 16) := by ring
    have h8Impl : 16 * (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 16) ≤ D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 17 := by
      have h9Impl : 0 ≤ D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 16) ≤ subalgebraInProof.x * (D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 16) :=
            mul_le_mul_of_nonneg_right hSubalgebraEqLeTrans_3 h9Impl
        _ = D ^ 2 * N ^ 2 * subalgebraInProof.x ^ 17 := by ring
    linarith
  have h10Impl : D * N * (4 * subalgebraInProof.x ^ 8) ≤ subalgebraInProof.I * subalgebraInProof.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h6Impl
  have h11Impl : D * N ≤ subalgebraInProof.I * subalgebraInProof.a₀ * (subalgebraInProof.x ^ 8)⁻¹ / 4 := by
    have e : subalgebraInProof.I * subalgebraInProof.a₀ * (subalgebraInProof.x ^ 8)⁻¹ / 4 = (subalgebraInProof.I * subalgebraInProof.a₀) / (4 * subalgebraInProof.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.valuationSubringSubalgebra p.1).b
    (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
    ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) - (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end ArtinLSeries.IPosFlatTheory

end
