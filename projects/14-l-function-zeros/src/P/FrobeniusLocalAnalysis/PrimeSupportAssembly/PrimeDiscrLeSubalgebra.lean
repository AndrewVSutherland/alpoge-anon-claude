module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraEqIic
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraEqValuationBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSubalgebra
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogLeSubalgebra
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound7
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound4
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValueNonneg

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RpowPosOfPosNEqTheory

theorem sumEqRange {ι κ : Type} [Fintype ι] (s : Finset κ) (submoduleSubmodule_2 SubfieldAlgebraicIndependent submoduleFrame_5 submoduleSubmoduleSubmoduleFrame SmoothHypersurfacesImpl : ι → ℝ) (wt iooCarrier : κ → ℝ)
    (idx toLexInProof : κ → ι → ℝ) (I a₀ G n MulNeZeroMapMulCondition f hPowerSeriesGt eCImpl D continuousLinearMapProj_2 lq idxToLex hLogBound_58 l2Impl MatrixPosDefCondition_4 NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (logInProof_156 : 0 ≤ hLogBound_58) (intermediateFieldInProof_132 : 0 ≤ NE) (coreInProof_94 : ∀ b, 0 ≤ SubfieldAlgebraicIndependent b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (hcountImpl : ∀ b, submoduleSubmodule_2 b + SubfieldAlgebraicIndependent b * submoduleSubmoduleSubmoduleFrame b / G - eCImpl ≤ SmoothHypersurfacesImpl b)
    (hENNRealGt : ∀ b, G * n * MulNeZeroMapMulCondition - submoduleFrame_5 b - G * n * f * hPowerSeriesGt ≤ submoduleSubmoduleSubmoduleFrame b)
    (hSmoothHypersurfacesEqIdx : ∀ b, SmoothHypersurfacesImpl b = ∑ p ∈ s, wt p * idx p b)
    (hflatImpl : ∀ p ∈ s, ∀ b, a₀ * idx p b - iooCarrier p ≤ toLexInProof p b)
    (aevalInProof_80 : ∑ p ∈ s, wt p * ∑ b, toLexInProof p b ≤
      D - continuousLinearMapProj_2 * a₀ * ∑ b, SubfieldAlgebraicIndependent b + hLogBound_58 / 2 * a₀ * MatrixPosDefCondition_4 + I * a₀ / (3 * t))
    (hr : lq - n * MulNeZeroMapMulCondition - idxToLex - hLogBound_58 ≤ continuousLinearMapProj_2) (differentiableOnEqExp : idxToLex + hLogBound_58 + n * f * hPowerSeriesGt ≤ l2Impl)
    (hce : eCImpl ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * iooCarrier p ≤ a₀ / (3 * t)) (hsq : MatrixPosDefCondition_4 ≤ G * NE) :
    ∑ b, submoduleSubmodule_2 b ≤ D / a₀ - lq * ∑ b, SubfieldAlgebraicIndependent b + ∑ b, (SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G + l2Impl * SubfieldAlgebraicIndependent b) + G * hLogBound_58 * NE + I / t := by
  have hSumEqSumNonneg_8 : 0 ≤ ∑ b, SubfieldAlgebraicIndependent b := Finset.sum_nonneg fun b _ => coreInProof_94 b
  have e3Impl : ∑ b, ∑ p ∈ s, wt p * toLexInProof p b = ∑ p ∈ s, wt p * ∑ b, toLexInProof p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, SmoothHypersurfacesImpl b ≤ ∑ p ∈ s, wt p * ∑ b, toLexInProof p b + I * ∑ p ∈ s, wt p * iooCarrier p := by
    have e1 : a₀ * ∑ b, SmoothHypersurfacesImpl b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hSmoothHypersurfacesEqIdx b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (toLexInProof p b + iooCarrier p) =
        ∑ p ∈ s, wt p * ∑ b, toLexInProof p b + I * ∑ p ∈ s, wt p * iooCarrier p := by
      simp only [mul_add, Finset.sum_add_distrib, e3Impl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [hflatImpl p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, SmoothHypersurfacesImpl b ≤ D - continuousLinearMapProj_2 * a₀ * ∑ b, SubfieldAlgebraicIndependent b + hLogBound_58 / 2 * a₀ * MatrixPosDefCondition_4 + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have frameInProof_2 : ∑ b, SmoothHypersurfacesImpl b ≤ D / a₀ - continuousLinearMapProj_2 * ∑ b, SubfieldAlgebraicIndependent b + hLogBound_58 / 2 * MatrixPosDefCondition_4 + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - continuousLinearMapProj_2 * ∑ b, SubfieldAlgebraicIndependent b + hLogBound_58 / 2 * MatrixPosDefCondition_4 + 2 * (I / (3 * t))) =
        D - continuousLinearMapProj_2 * a₀ * ∑ b, SubfieldAlgebraicIndependent b + hLogBound_58 / 2 * a₀ * MatrixPosDefCondition_4 + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have hAddBound_18 : ∀ b, submoduleSubmodule_2 b ≤ SmoothHypersurfacesImpl b - n * MulNeZeroMapMulCondition * SubfieldAlgebraicIndependent b + SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G + n * f * hPowerSeriesGt * SubfieldAlgebraicIndependent b + eCImpl := by
    intro b
    have h2 : SubfieldAlgebraicIndependent b * (G * n * MulNeZeroMapMulCondition - submoduleFrame_5 b - G * n * f * hPowerSeriesGt) ≤ SubfieldAlgebraicIndependent b * submoduleSubmoduleSubmoduleFrame b :=
      mul_le_mul_of_nonneg_left (hENNRealGt b) (coreInProof_94 b)
    have h3 : SubfieldAlgebraicIndependent b * (G * n * MulNeZeroMapMulCondition - submoduleFrame_5 b - G * n * f * hPowerSeriesGt) / G ≤ SubfieldAlgebraicIndependent b * submoduleSubmoduleSubmoduleFrame b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : SubfieldAlgebraicIndependent b * (G * n * MulNeZeroMapMulCondition - submoduleFrame_5 b - G * n * f * hPowerSeriesGt) / G =
        n * MulNeZeroMapMulCondition * SubfieldAlgebraicIndependent b - SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G - n * f * hPowerSeriesGt * SubfieldAlgebraicIndependent b := by
      field_simp
    linarith [hcountImpl b]
  have hsum : ∑ b, submoduleSubmodule_2 b ≤ ∑ b, SmoothHypersurfacesImpl b - n * MulNeZeroMapMulCondition * ∑ b, SubfieldAlgebraicIndependent b + ∑ b, SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G +
      n * f * hPowerSeriesGt * ∑ b, SubfieldAlgebraicIndependent b + I * eCImpl := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hAddBound_18 b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - idxToLex - hLogBound_58) * ∑ b, SubfieldAlgebraicIndependent b ≤ (continuousLinearMapProj_2 + n * MulNeZeroMapMulCondition) * ∑ b, SubfieldAlgebraicIndependent b :=
    mul_le_mul_of_nonneg_right (by linarith) hSumEqSumNonneg_8
  have hl' : (idxToLex + hLogBound_58 + n * f * hPowerSeriesGt) * ∑ b, SubfieldAlgebraicIndependent b ≤ l2Impl * ∑ b, SubfieldAlgebraicIndependent b := mul_le_mul_of_nonneg_right differentiableOnEqExp hSumEqSumNonneg_8
  have hPowIdentity_106 : I * eCImpl ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have hSqrtEqSqrtNonneg : hLogBound_58 / 2 * MatrixPosDefCondition_4 ≤ G * hLogBound_58 * NE := by
    have h1 : hLogBound_58 / 2 * MatrixPosDefCondition_4 ≤ hLogBound_58 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * hLogBound_58 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G + l2Impl * SubfieldAlgebraicIndependent b) = ∑ b, SubfieldAlgebraicIndependent b * submoduleFrame_5 b / G + l2Impl * ∑ b, SubfieldAlgebraicIndependent b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have e4 : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem ncardCardEqFilter {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    iicPrime_2 (frobeniusWeight L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * iccLog_3 (p.1.1.P : ℕ) (R.L' p).frameInProof ((R.q₀ : ℝ) ^ 2) U f := by
  rw [iicIdentity_3, R.subalgebraEqIic (fun P c => iccLog_3 P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end RpowPosOfPosNEqTheory

open Classical in
theorem SubalgebraGamPrimitiveElementData.rangeEqIdeal (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hR : AlgebraMapToExtCondition L) (hC : IicPrimeCardCondition (frobeniusWeight L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      ∑ b, iicRexp (frobeniusWeight L) K₀ (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) ≤
        subalgebraInProof.D / (subalgebraInProof.h * subalgebraInProof.x) - Real.log subalgebraInProof.q * ∑ b, rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) +
          ∑ b, (rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) *
              eNNRealLeMetric (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log subalgebraInProof.x ^ 2 * rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) + subalgebraInProof.I / Real.sqrt subalgebraInProof.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := SubalgebraGamPrimitiveElementData.fderivEqMul hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ gamPrimitiveElementConstant_8 (le_of_max_le_left hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := hc₂ gamPrimitiveElementConstant_8 (le_of_max_le_right hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hx₃⟩ := RpowPosOfPosNEqTheory.logIdentity_6 (L := L) β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  obtain ⟨x₄, hSubalgebraEqLeTrans_4⟩ := RpowPosOfPosNEqTheory.subalgebraBound_17 (L := L) β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B C
  obtain ⟨x₅, hSubalgebraEqLeTrans_8⟩ := RpowPosOfPosNEqTheory.subalgebraBound_19 (L := L) β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun subalgebraInProof R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have hPowLeX_3 : x₄ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have hSubalgebraEqLeTrans_2 : x₅ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have hSubalgebraEqLeTrans_15 : (2 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have hclImpl := hx₁ subalgebraInProof R hx1
  obtain ⟨hflatImpl, -⟩ := hx₂ subalgebraInProof R hx2
  have differentiableOnEqExp := hx₃ subalgebraInProof R hx3
  have hce := hSubalgebraEqLeTrans_4 subalgebraInProof R hPowLeX_3
  have hfe := hSubalgebraEqLeTrans_8 subalgebraInProof R hSubalgebraEqLeTrans_2
  have hSubalgebraIdentity_72 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hxpos : 0 < subalgebraInProof.x := by linarith
  have hT : (1 : ℝ) ≤ subalgebraInProof.sc.T := by linarith [subalgebraInProof.sc.tEqLeSelfPowLe]
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ subalgebraInProof.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ subalgebraInProof.h := le_trans isPreconnectedInProof_12 subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have ha₀ : 0 < subalgebraInProof.a₀ := by
    show 0 < subalgebraInProof.h * subalgebraInProof.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ subalgebraInProof.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) subalgebraInProof.hPowBound_8
  have sinInProof_4 : 0 < R.valuationBound_2 := div_pos hη (by exact_mod_cast R.hValuePos_9)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
    nlinarith [R.hANonneg]
  have hxq : subalgebraInProof.x < R.q₀ := by
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.hSubalgebraBound_2
  have hAlgebraMapEqLL : Real.log subalgebraInProof.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hZImpl : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have hsh : ∀ c p, 0 ≤ frobeniusWeight L c p := by
    intro c p
    unfold frobeniusWeight
    split_ifs <;> positivity
  have hF := fun b => RpowPosOfPosNEqTheory.subalgebraEqValuationBound R hSubalgebraIdentity_72 b
  have coreInProof_94 : ∀ b, 0 ≤ rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg hSubalgebraIdentity_72)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.logLeFinrank, 0 ≤ subalgebraInProof.w.logCard p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card subalgebraInProof.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin subalgebraInProof.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ sumLeSum : L ≃ₐ[ℚ] L, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) :=
          Finset.sum_le_sum fun τ _ => RpowPosOfPosNEqTheory.logLeSubalgebra hSubalgebraIdentity_72 ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := RpowPosOfPosNEqTheory.sumEqRange (ι := Fin subalgebraInProof.I) (κ := R.supp) R.logLeFinrank
    (fun b => iicRexp (frobeniusWeight L) K₀ (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b))
    (fun b => rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b)) (fun b => eNNRealLeMetric (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, mvPolynomialIdentity_6 R.valuationBound_2 (Real.log R.q₀) subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ u)
    (fun b => iicPrime_2 (frobeniusWeight L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.subalgebraValuationBound b) (R.subalgebraValuationBound b))
    (fun p => subalgebraInProof.w.logCard p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * (R.L' p).expInProof_12 ((R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).localResolutionData_2 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => iccLog_3 (p.1.1.P : ℕ) (R.L' p).frameInProof ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.subalgebraValuationBound b))
    (fun p b => (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b))
    (subalgebraInProof.I : ℝ) subalgebraInProof.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (subalgebraInProof.sc.n : ℝ) (Real.log R.q₀) R.valuationBound_2
    (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (subalgebraInProof.sc.n : ℝ) ^ 2 * (((subalgebraInProof.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log subalgebraInProof.x) / 10))
    subalgebraInProof.D (R.r' * Real.log Q) (Real.log subalgebraInProof.q) (3 * Real.log subalgebraInProof.sc.lo) (Real.log Q) (Real.log subalgebraInProof.x ^ 2)
    (∑ ν : Fin subalgebraInProof.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η))) (Real.sqrt subalgebraInProof.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) coreInProof_94 hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact iicRexpLeAdd (frobeniusWeight L) hsh K₀ C hCK sinInProof_4 (Real.log_nonneg hSubalgebraIdentity_72) hAlgebraMapEqLL hZImpl (subalgebraInProof.repEqZero b)
        (mvPolynomialIdentity_6 R.valuationBound_2 (Real.log R.q₀) subalgebraInProof.sc.n (subalgebraInProof.repEqZero b)) h0 hn hs hst hj (valueNonneg_142 hn) (nBound_6 h0)
        (fun τ u hu => valueEqZero_296 sinInProof_4 τ hu) (fun τ => mulIdentity_601 sinInProof_4 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact cardLeSum_3 sinInProof_4 (Real.log_nonneg hSubalgebraIdentity_72) hAlgebraMapEqLL.le h0 hn hs hst hj)
    (fun b => RpowPosOfPosNEqTheory.ncardCardEqFilter R _ _)
    (fun p _ b => by
      have h := LocalResolutionData.frameLeFlat (hflatImpl p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, R.S k.1) = R.subalgebraValuationBound b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact RpowPosOfPosNEqTheory.univEqSubalgebra R hSubalgebraIdentity_72 b τ u
      have hfb : (fun τ j => ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, (R.L' p).flat subalgebraInProof.a₀ (R.S k.1) τ j) =
          R.localResolutionData_3 p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.subalgebraInProof_18 k = b) (fun k => by simp)
          (fun k => (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    hclImpl (R.logBound_253 hlo) differentiableOnEqExp hce hfe hsq
  exact key

open Classical in
theorem QuantitativeNeZeroStartScData.primeDiscrLeSubalgebra {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (hI : subalgebraInProof.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, iicRexp (frobeniusWeight L) K₀ (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) ≤
      subalgebraInProof.D / (subalgebraInProof.h * subalgebraInProof.x) - Real.log subalgebraInProof.q * ∑ b, rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) +
        ∑ b, (rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) *
            eNNRealLeMetric (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log subalgebraInProof.x ^ 2 * rexpInProof (Real.log subalgebraInProof.x) (univFilter_10 L subalgebraInProof.η subalgebraInProof.detEqFromCols subalgebraInProof.start subalgebraInProof.ψ b)) +
        C * ∑ ν, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) + subalgebraInProof.I / Real.sqrt subalgebraInProof.x := by
  have hN : subalgebraInProof.N = 0 := by
    by_contra h
    have := (subalgebraInProof.detEqFromCols ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin subalgebraInProof.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin subalgebraInProof.N) := by rw [hN]; infer_instance
  have hD := RpowPosOfPosNEqTheory.valueNonneg_4 hN
  have hT : (1 : ℝ) ≤ subalgebraInProof.sc.T := by linarith [subalgebraInProof.sc.tEqLeSelfPowLe]
  have hh : (1 : ℝ) ≤ subalgebraInProof.h := le_trans (one_le_pow₀ hT) subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have hx : 0 < subalgebraInProof.x := by
    have h1 := subalgebraInProof.sc.nBound
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end ArtinLSeries
