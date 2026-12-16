module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ERealCoeLeCoeIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

namespace SubBoundedLatticeHomData
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalIdentityEqStep (s : K) (ξ : L2Filtration L.S) (a : ℝ) :
    (L.evalIdentity_14 s ξ).step a = L.ev s (ξ.step a) := rfl
theorem evalIdentityEqX (s : K) (x : M.F) : L.evalIdentity_14 s (L.constantCoeffIdentity_2 x) = x := by
  exact L2Filtration.ext (funext fun a => L.hUIdentity s _)
theorem valueEqZero_192 (x : M.F) : L.stepSub_2 (L.constantCoeffIdentity_2 x) = 0 := by
  simp [stepSub_2, constantCoeffIdentity_2, L.valueEqZero_43]
private theorem evalIdentityEqZero (s : K) : L.evalIdentity_14 s 0 = 0 := by
  exact L2Filtration.valueEqZero_47 _ _ _
private theorem valueEqZero_279 : L.stepSub_2 0 = 0 := by
  simp [stepSub_2, L2Filtration.stepEqBot, apply_ite L.dg, L.botMapBot.top, L.botMapBot.bot]
theorem evalIdentityIdentity_8 (s : K) (c : ℝ≥0) (ξ : L2Filtration L.S) : L.evalIdentity_14 s (c • ξ) = c • L.evalIdentity_14 s ξ := by
  exact L2Filtration.lipschitzWithMkOneEq _ _ _ c ξ
theorem evalIdentityIdentity_21 (s : K) (c : ℝ) (ξ : L2Filtration L.S) :
    L.evalIdentity_14 s (ξ.shift c) = (L.evalIdentity_14 s ξ).shift c := rfl
theorem evalIdentityIdentity_11 (s : K) (ξ : L2Filtration L.S) : radius (L.evalIdentity_14 s ξ) = radius ξ := by
  exact (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2
private theorem matrixBound_163 (s : K) (ξ ζ : L2Filtration L.S) : conePairing ξ ζ ≤ conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) := by
  exact (L2Filtration.matrixIdentity_18 _ _ _ ξ ζ).1
theorem distBound_40 (s : K) (ξ ζ : L2Filtration L.S) : dist (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) ≤ dist ξ ζ := by
  have h := (L2Filtration.lipschitzWithInProof (L.ev s) (L.aevalEqEval_2 s) (L.specMapIdentity_4 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem stepConditionIff (s : K) {ξ : L2Filtration L.S} : StepCondition (L.evalIdentity_14 s ξ) R ↔ StepCondition ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => CompleteRankLattice.aEqTop (by
      rw [← L.aevalEqEval_2 s x, h, L.hOneIdentity_3, ← hM]; exact le_rfl),
      fun h => h ▸ L.specMapIdentity_4 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => CompleteRankLattice.aEqBot (le_of_eq (by rw [← L.aevalEqEval_2 s x, h, CompleteRankLattice.val_bot])),
      fun h => h ▸ L.botIdentity_27 s⟩
  simp only [StepCondition, evalIdentity_14, L2Filtration.stepIdentity_2, top, bot]
theorem mulIdentity_109 (c : ℝ≥0) (ξ : L2Filtration L.S) : L.stepSub_2 (c • ξ) = c * L.stepSub_2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RadialMetricAction.zero_smul', valueEqZero_279, ENNReal.coe_zero, zero_mul]
  · simp only [stepSub_2, L2Filtration.stepBoundInProof hc, div_eq_inv_mul]
    rw [← lintegral_map (L.botMapBot.measurableGtStep ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem natAbsIdentity_16 (c : ℝ) (ξ : L2Filtration L.S) : L.stepSub_2 (ξ.shift c) = L.stepSub_2 ξ := by
  simp only [stepSub_2, L2Filtration.natAbsEqStep]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem stepSubBound_2 {ξ ζ : L2Filtration L.S} (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) :
    L.stepSub_2 (ξ ⊞₂ ζ) ≤ L.stepSub_2 ξ + L.stepSub_2 ζ := by
  exact L.botMapBot.stepBoundInProof_24 L.hOneIdentity_3 hξ hζ
private theorem matrixLeToReal_3 {ξ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R) (h₁ : L.stepSub_2 ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (conePairing (L2Filtration.ofLatticeElement (L.ev s y)) (L.evalIdentity_14 s ξ) - conePairing (L2Filtration.ofLatticeElement y) ξ) ≤
      (L.stepSub_2 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, conePairing (L2Filtration.ofLatticeElement (L.ev s y)) (L.evalIdentity_14 s ξ) - conePairing (L2Filtration.ofLatticeElement y) ξ =
      ∫ a in -R..R, L.logInProof s (ξ.step a) y := by
    intro s _
    rw [RadialMetricAction.matrixIdentity (L2Filtration.ofLatticeElement (L.ev s y)), RadialMetricAction.matrixIdentity (L2Filtration.ofLatticeElement y),
      ((L.stepConditionIff s).2 hξ).matrixEqRange_2 hR, hξ.matrixEqRange_2 hR, L.aevalEqEval_2, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrableGtStep (L.evalIdentity_14 s ξ) (L.ev s y) _ _)
        (intervalIntegrableGtStep ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.logInProof s (ξ.step a) y) volume (-R) R :=
    fun s _ => (intervalIntegrableGtStep (L.evalIdentity_14 s ξ) (L.ev s y) _ _).sub
      (intervalIntegrableGtStep ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.logInProof s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((integrableGtStep_12 h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [stepDistinct_2 h₁] with a ha
        have := logLeToReal ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (integrableGtStep_12 h₁).intervalIntegrable
        intervalIntegrable_const, stepEqStepSub hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem matrixLeToReal_2 {ξ ζ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R) (hζ : StepCondition ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞)
    (h₂ : L.stepSub_2 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ) ≤
      2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal) := by
  have e : ∀ s ∈ T, conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ = ∫ a in -R..R,
      (conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 s ξ).step a)) (L.evalIdentity_14 s ζ) - conePairing (L2Filtration.ofLatticeElement (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.stepConditionIff s).2 hξ
    rw [L2Filtration.matrixIdentity_60 hR hs.1 hs.2, L2Filtration.matrixIdentity_60 hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (L2Filtration.intervalIntegrableGtMatrix _ _ _ _)
        (L2Filtration.intervalIntegrableGtMatrix ξ ζ _ _),
      show (L.evalIdentity_14 s ζ).firstMoment = ζ.firstMoment from L2Filtration.measurableSndEq _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 s ξ).step a)) (L.evalIdentity_14 s ζ) -
      conePairing (L2Filtration.ofLatticeElement (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (L2Filtration.intervalIntegrableGtMatrix _ _ _ _).sub (L2Filtration.intervalIntegrableGtMatrix _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 s ξ).step a)) (L.evalIdentity_14 s ζ) - conePairing (L2Filtration.ofLatticeElement (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.stepSub_2 ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((integrableGtStep_12 h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [stepDistinct_2 h₁] with a ha using L.matrixLeToReal_3 hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((integrableGtStep_12 h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, stepEqStepSub hξ h₁, smul_eq_mul]
      ring
theorem matrixLeToReal {ξ ζ : L2Filtration L.S} (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hξ : StepCondition ξ R)
    (hζ : StepCondition ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    (𝔼 i, (conePairing (L.evalIdentity_14 (ν i) ξ) (L.evalIdentity_14 (ν i) ζ) - conePairing ξ ζ)) ≤
      π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal)) := by
  exact hν.mulBoundInProof_73 (f := fun s => conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ)
    (fun s => sub_nonneg.2 (L.matrixBound_163 s ξ ζ)) fun T => L.matrixLeToReal_2 hR hξ hζ h₁ h₂ T
theorem distLeMatrix_7 (s : K) (ξ ζ : L2Filtration L.S) : dist (L.evalIdentity_14 s (ξ ⊞₂ ζ)) (L.evalIdentity_14 s ξ ⊞₂ L.evalIdentity_14 s ζ) ^ 2 ≤
    2 * (conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ) := by
  have h1 := RadialMetricAction.matrixBound (L.evalIdentity_14 s (ξ ⊞₂ ζ)) (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ)
  have h2 := L.matrixBound_163 s (ξ ⊞₂ ζ) ξ
  have h3 := L.matrixBound_163 s (ξ ⊞₂ ζ) ζ
  have h4 := RadialMetricAction.matrixBound ξ ξ ζ
  have h5 := RadialMetricAction.matrixBound ζ ξ ζ
  rw [RadialMetricAction.matrixIdentity (ξ ⊞₂ ζ)] at h2 h3
  rw [RadialMetricAction.matrixEqPow] at h4 h5
  rw [RadialMetricAction.matrixIdentity ζ ξ] at h5
  rw [RadialMetricAction.integrableOnEqIoi, L.evalIdentityIdentity_11, RadialMetricAction.powEqMatrix, RadialMetricAction.powEqMatrix, L.evalIdentityIdentity_11, L.evalIdentityIdentity_11]
  linarith

private theorem subalgebraEndEqCompletionIdentity (z : ι → M.F) (ξ : L2Filtration L.S) :
    L.subalgebraEnd_2 ν ϑ z ξ = (𝔼 i, radius (z i) ^ 2) / 2 - L.matrixEvalIdentity ν ϑ z ξ + radius ξ ^ 2 / 2 := by
  simp only [subalgebraEnd_2, matrixEvalIdentity, RadialMetricAction.integrableOnEqIoi, evalIdentityIdentity_11, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem matrixLePow_19 {z : ι → M.F} {ξ : L2Filtration L.S} : L.StepSubSubalgebraEndCondition ν ϑ z ξ ↔ L.stepSub_2 ξ ≠ ∞ ∧
    ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.matrixEvalIdentity ν ϑ z ζ - conePairing ζ ξ ≤ L.matrixEvalIdentity ν ϑ z ξ - radius ξ ^ 2 := by
  simp only [StepSubSubalgebraEndCondition, subalgebraEndEqCompletionIdentity, RadialMetricAction.integrableOnEqIoi]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem topIdentity_3 {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) : conePairing (L2Filtration.ofLatticeElement ⊤) x = x.firstMoment := by
  rw [L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul]
private theorem intervalIntegrableGtMatrix_3 (s : K) (ξ : L2Filtration L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => conePairing y (L2Filtration.ofLatticeElement (L.ev s (ξ.step c)))) volume a b := by
  simp only [RadialMetricAction.matrixIdentity y]
  exact L2Filtration.intervalIntegrableGtMatrix (L.evalIdentity_14 s ξ) y a b
omit [Nonempty ι] in
private theorem intervalIntegrableGtLab (z : ι → M.F) (ξ : L2Filtration L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.lab ν z (ξ.step c)) volume a b := by
  simp only [lab, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem labIdentity_20 (z : ι → M.F) {ξ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R)
    (h : L.stepSub_2 ξ ≠ ∞) : L.matrixEvalIdentity ν ϑ z ξ = -R * L.lab ν z ⊤ +
      ∫ a in -R..R, (L.lab ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ) = -R * conePairing (z i) (L2Filtration.ofLatticeElement (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, conePairing (z i) (L2Filtration.ofLatticeElement (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.stepConditionIff (ν i)).2 hξ
    rw [RadialMetricAction.matrixIdentity (z i) (L.evalIdentity_14 (ν i) ξ), L2Filtration.matrixIdentity_60 hR hi.1 hi.2, L.specMapIdentity_4,
      RadialMetricAction.matrixIdentity (z i) (L2Filtration.ofLatticeElement ⊤), topIdentity_3]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => RadialMetricAction.matrixIdentity _ _
  have hlab : ∫ a in -R..R, L.lab ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, conePairing (z i) (L2Filtration.ofLatticeElement (L.ev (ν i) (ξ.step a))) := by
    simp only [lab, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.intervalIntegrableGtLab z ξ _ _)
      ((integrableGtStep_12 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    stepEqStepSub hξ h, hlab]
  simp only [matrixEvalIdentity, lab, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem matrixBound_202 (hValuePos_4 : 0 ≤ ϑ) {z : ι → M.F} {h : L2Filtration L.S}
    (H : ∀ (ζ : L2Filtration L.S) (A : ℝ≥0), StepCondition ζ A → L.stepSub_2 ζ ≠ ∞ → L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing h ζ)
    {ζ : L2Filtration L.S}
    (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing h ζ := by
  have hc : Continuous fun x => (𝔼 i, conePairing (z i) (L.evalIdentity_14 (ν i) x)) - conePairing h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (continuousMatrix_3 (z i)).comp
      (L2Filtration.lipschitzWithInProof _ _ _).continuous).div_const _).sub (continuousMatrix_3 h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (L2Filtration.tendstoGeAtTop ζ)) fun A =>
    show _ ≤ ϑ * (L.stepSub_2 ζ).toReal by
      have hA := H (ζ.truncate A) A (StepCondition.inlConditionLeDist A ζ) (ne_top_of_le_ne_top hζ (stepSubBound A ζ))
      simp only [matrixEvalIdentity] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (stepSubBound A ζ)) hValuePos_4]
  simp only [matrixEvalIdentity]
  linarith
theorem existsMatrixIsUnit (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, StepCondition (z i) R) : ∃ ξ, L.StepSubSubalgebraEndCondition ν ϑ z ξ ∧ StepCondition ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.labDistinct hν hValuePos_4 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.intervalIntegrableGtLab z h _ _).sub (L2Filtration.intervalIntegrableGtMatrix h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ hValuePos_4.ne']
  have hfin : L.stepSub_2 h ≠ ∞ := stepSubDistinct hR' (fun a => (heq a).1) hint
  have top : L.lab ν z ⊤ = h.firstMoment := by
    have := (heq (-R)).2
    rwa [hR'.1, L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero, topIdentity_3] at this
  have self : L.matrixEvalIdentity ν ϑ z h = radius h ^ 2 := by
    rw [L.labIdentity_20 z hR hR' hfin, ← RadialMetricAction.matrixEqPow, L2Filtration.matrixIdentity_60 hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.matrixLePow_19.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, RadialMetricAction.matrixIdentity]
  refine L.matrixBound_202 hValuePos_4.le (fun ζ A hA hfA => ?_) hζ
  rw [L.labIdentity_20 z A.coe_nonneg hA hfA, RadialMetricAction.matrixIdentity,
    L2Filtration.matrixIdentity_60 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.intervalIntegrableGtLab z ζ _ _).sub
      ((integrableGtStep_12 hfA).intervalIntegrable.const_mul ϑ))
    (L2Filtration.intervalIntegrableGtMatrix ζ h _ _) ?_)
  filter_upwards [stepDistinct_2 hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ finiteIndexInProof : L2Filtration L.S}

theorem StepSubSubalgebraEndCondition.powIdentity_53 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : L.matrixEvalIdentity ν ϑ z ξ = radius ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.matrixLePow_19.1 h
  have h0 := H 0 (by simp [valueEqZero_279])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [mulIdentity_109, ENNReal.mul_eq_top, hf])
  simp only [matrixEvalIdentity, evalIdentityEqZero, evalIdentityIdentity_8, valueEqZero_279, mulIdentity_109, RadialMetricAction.matrixEqZero, RadialMetricAction.matrixEqZero_2,
    RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixEqPow, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem StepSubSubalgebraEndCondition.finrankBound_22 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) {ζ : L2Filtration L.S} (hζ : L.stepSub_2 ζ ≠ ∞) :
    L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing ζ ξ := by
  have H := (L.matrixLePow_19.1 h).2 ζ hζ
  rw [h.powIdentity_53] at H
  linarith
theorem StepSubSubalgebraEndCondition.subalgebraEndLeIntegralClosure (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : L.subalgebraEnd_2 ν ϑ z ξ ≤ (𝔼 i, radius (z i) ^ 2) / 2 := by
  rw [L.subalgebraEndEqCompletionIdentity z ξ, h.powIdentity_53]
  linarith [sq_nonneg (radius ξ)]
theorem StepSubSubalgebraEndCondition.evalBoundInProof (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCondition ν ϑ z' finiteIndexInProof) :
    dist ξ finiteIndexInProof ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.finrankBound_22 h'.1
  have e2 := h.powIdentity_53
  have e3Impl := h'.finrankBound_22 h.1
  have e4 := h'.powIdentity_53
  simp only [matrixEvalIdentity] at e1 e2 e3Impl e4
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (RadialMetricAction.matrixLeDist_3 (z i) (z' i) (L.evalIdentity_14 (ν i) ξ) (L.evalIdentity_14 (ν i) finiteIndexInProof)).trans
      (mul_le_mul_of_nonneg_left (L.distBound_40 (ν i) ξ finiteIndexInProof) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := RadialMetricAction.integrableOnEqIoi ξ finiteIndexInProof
  rw [RadialMetricAction.matrixIdentity finiteIndexInProof ξ] at e1
  have key : dist ξ finiteIndexInProof ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ finiteIndexInProof := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ finiteIndexInProof).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem distIdentity_71 (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (x y : M.F) : dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) = dist x y := by
  exact (FiniteMassSubmoduleSystem.isometryCone φ hφ).dist_eq x y
private theorem pullDivisibility (L : SubBoundedLatticeHomData M hM) (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) :
    ∃ Ψ : L2Filtration L.S → L2Filtration L.S, Isometry Ψ ∧
      (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (L.evalIdentity_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ ∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R := by
  obtain ⟨ψ, hvImpl, logHeightLeFinrank, torsionPoints⟩ := L.push φ hφ
  refine ⟨L2Filtration.mapRankPreserving ⟨ψ, OrderHomClass.mono ψ⟩ hvImpl (map_top ψ),
    L2Filtration.isometryInProof_4 _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => torsionPoints (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact L2Filtration.ext (funext fun a => logHeightLeFinrank s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem appSub_2 (L : SubBoundedLatticeHomData M hM) (φ φ' : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ'.app ι A) = FiniteMassSubmoduleSystem.rank A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : L2Filtration L.S → L2Filtration L.S, Isometry Ψ ∧
      (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (L.evalIdentity_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : L2Filtration L.S),
        0 ≤ ϑ →
        L.StepSubSubalgebraEndCondition ν ϑ z ζ → L.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, coeffIffRange⟩ := L.pullDivisibility φ hφ
  obtain ⟨toAffinePoint_50, -, evalEqZero_5, kLeFinrank, -⟩ := L.pullDivisibility φ' hφ'
  refine ⟨Ψ, iso, ev, dg, coeffIffRange, fun {ι} _ _ ν ϑ z ζ ζ' hValuePos_4 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (FiniteMassSubmoduleSystem.mapFiltration φ' (hφ' Unit) y) = dist (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) x) y :=
    fun x y => by
      rw [← distIdentity_71 φ' (hφ' Unit) (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) x), show FiniteMassSubmoduleSystem.mapFiltration φ' (hφ' Unit)
        (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) x) = x from L2Filtration.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (kLeFinrank ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.subalgebraEnd_2 ν ϑ z (toAffinePoint_50 ζ') ≤ L.subalgebraEnd_2 ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) ζ' := by
    simp only [subalgebraEnd_2, evalEqZero_5, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (kLeFinrank ζ')) hValuePos_4)
  have h4 : L.subalgebraEnd_2 ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.subalgebraEnd_2 ν ϑ z ζ := by
    simp only [subalgebraEnd_2, ev, distIdentity_71]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) hValuePos_4)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (toAffinePoint_50 ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end SubBoundedLatticeHomData

end ArithmeticProofFramework.ResidueGeometry
