import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.PeriodPair

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem differentiableOnGtOfComplex_6 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) HsInProof :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem differentiableOnGtDiscriminant : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) HsInProof :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem differentiableOnInProof_12 : DifferentiableOn ℂ upperHalfPlaneOfComplex HsInProof :=
  (differentiableOnGtOfComplex_6.pow 3).div differentiableOnGtDiscriminant (fun _ _ => discriminant_ne_zero _)

theorem discriminantIdentity_3 (γ : SL(2, ℤ)) (τ : ℍ) : discriminantInProof (γ • τ) = discriminantInProof τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hNeInProof : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold discriminantInProof
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem discriminantBound (y0Impl : ℝ) (hy0 : 0 < y0Impl) : ∃ C : ℝ, ∀ τ : ℍ, y0Impl ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with hArgIdentity
  have finiteDimensionalInProof_43 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * y0Impl) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * y0Impl < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨finiteDimensionalInProof_43.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with rangePolynomial_2
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [rangePolynomial_2, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have hslImpl : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, hslImpl, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem rangeConditionGt (q : ℂ) (hq : q ≠ 0) : JInvariantUnlikelyIntersections.P.haveILimUnder q = G q := by
  simp only [JInvariantUnlikelyIntersections.P.haveILimUnder, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem upperHalfPlaneEqOne_2 : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.tendstoGtAtImInfty.limUnder_eq

theorem analyticAtInProof_4 : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [upperHalfPlaneEqOne_2]; norm_num)

theorem EvalEvalCondition : G 0 = 0 := by
  simp only [G, upperHalfPlaneEqOne_2, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem valueEqZero_45 : JInvariantUnlikelyIntersections.P.haveILimUnder 0 = 0 := by
  have h1 : JInvariantUnlikelyIntersections.P.haveILimUnder 0 = limUnder (𝓝[≠] (0 : ℂ)) JInvariantUnlikelyIntersections.P.haveILimUnder :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := analyticAtInProof_4.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [EvalEvalCondition] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (rangeConditionGt q hq).symm)

theorem gIdentity_47 : JInvariantUnlikelyIntersections.P.haveILimUnder = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, valueEqZero_45, EvalEvalCondition]
  · exact rangeConditionGt q hq

theorem analyticAtInProof_66 : AnalyticAt ℂ JInvariantUnlikelyIntersections.P.haveILimUnder 0 := by
  rw [gIdentity_47]
  exact analyticAtInProof_4

end

end JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory

namespace JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem normBoundInProof_131 : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.tendstoGtAtImInfty.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem computableGtTail : ∃ ContainsSpecialLinearPtsCondition C : ℝ, ∀ z : ℂ, ContainsSpecialLinearPtsCondition ≤ z.im →
    upperHalfPlaneOfComplex z * JInvariantUnlikelyIntersections.P.haveILimUnder (eeImpl z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖upperHalfPlaneOfComplex z‖ := by
  obtain ⟨A, hA⟩ := normBoundInProof_131
  obtain ⟨C1, hcomapImpl⟩ := discriminantBound 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have hz1Impl : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have hValueNeZero_47 : τ.im = z.im := rfl
  have hjC : upperHalfPlaneOfComplex z = discriminantInProof τ := by
    unfold upperHalfPlaneOfComplex
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have hAevalDistinct_2 : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : eeImpl z = Function.Periodic.qParam 1 (τ : ℂ) := JInvariantUnlikelyIntersections.periodicIdentity_3 z
  have hh : JInvariantUnlikelyIntersections.P.haveILimUnder (eeImpl z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, rangeConditionGt _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hjC, hh]
    unfold discriminantInProof
    field_simp
  · rw [hjC]
    have hD := hcomapImpl τ (by rw [hValueNeZero_47]; exact hz1Impl)
    rw [hValueNeZero_47] at hD
    have hNNRealIdentity : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have hexpImpl := Real.exp_pos (-2 * Real.pi * z.im)
    have hNormEqLtOfLtOfLe : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have hMap_3 : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖discriminantInProof τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold discriminantInProof
      rw [norm_div, norm_pow]
    have hEPos := Real.exp_pos (2 * Real.pi * z.im)
    have hkeyImpl : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖discriminantInProof τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) hNNRealIdentity]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD hEPos.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have differentiableOnEqExp := Real.log_le_log (by positivity) hkeyImpl
    rw [Real.log_div hEPos.ne' (by positivity), Real.log_exp] at differentiableOnEqExp
    linarith

theorem j2Impl : JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition := by
  intro c
  obtain ⟨τ, hτ⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_27 c
  refine ⟨τ, ?_⟩
  unfold discriminantInProof
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory

namespace JInvariantUnlikelyIntersections.J

theorem mulIdentityOfReal : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition :=
  ⟨⟨ContinuousOnDslopeCuspFunctionZeroTheory.differentiableOnInProof_12, ContinuousOnDslopeCuspFunctionZeroTheory.differentiableOnGtDiscriminant⟩, ContinuousOnDslopeCuspFunctionZeroTheory.discriminantIdentity_3, ContinuousOnDslopeCuspFunctionZeroTheory.discriminantBound,
    ContinuousOnDslopeCuspFunctionZeroTheory.analyticAtInProof_66, ContinuousOnDslopeCuspFunctionZeroTheory.valueEqZero_45, ContinuousOnDslopeCuspFunctionZeroTheory.computableGtTail⟩

theorem symOfApply : JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition := ContinuousOnDslopeCuspFunctionZeroTheory.j2Impl

end JInvariantUnlikelyIntersections.J
