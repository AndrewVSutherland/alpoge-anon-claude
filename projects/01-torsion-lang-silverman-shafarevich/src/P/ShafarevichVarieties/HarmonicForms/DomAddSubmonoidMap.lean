import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
import P.ShafarevichVarieties.HarmonicForms.ExpNegInvGlueIntegralCompComm

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

theorem domAddSubmonoidMap : ContDiffAtCondition_2 → NormedAddCommGroupNormedSpace_20 → CthickeningCondition := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := FullCondition.contDiffEqFderiv n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have toSubringInProof : Continuous κ := hκ.test.2.1.continuous
  have mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.aevalIdentity_12 (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := FullCondition.singleIdentity_77 G.a G.b
  obtain ⟨ι, hι⟩ := FullCondition.existsContinuousLinearMapRestrict G.i
  obtain ⟨B, hB⟩ := FullCondition.existsLinearMapMkContinuous G.q
  have hd : ∀ (f : E n → V) (y : E n), G.contDiffAtInProof f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂FullCondition.isUnitIffEval n ε := by
    intro g hg
    funext y
    rw [← FullCondition.supportIdentity_10 toSubringInProof mvPolynomialInProof hε.le ι hg y]
    simp only [NormedAddCommGroupNormedSpaceCond.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have prodEqMul : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (FullCondition.isUnitIffEval n ε) (fun p => p.2 • p.1) K f prodEqMul hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (FullCondition.univGtEval toSubringInProof mvPolynomialInProof (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => FullCondition.normBoundInProof_36 mvPolynomialInProof hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (FullCondition.integrableGt_11 toSubringInProof mvPolynomialInProof ε ci) (FullCondition.normBoundInProof_5 mvPolynomialInProof ε fun p => -ι p.1)
  have hBLeMax : IsCompactContDiffCondition (cthickening ε K) (normedAddCommGroupNormedSpace κ ε f) := t1
  have hAlgebraMapEqHd : ∀ y X, fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have aevalLeMul : IsCompactContDiffCondition K (G.contDiffAtInProof f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have aevalIff_3 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨hBLeMax, by rw [hh f hfc]; exact t2, ?_, ?_, aevalLeMul, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have ikImpl : Integrable κ := toSubringInProof.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) mvPolynomialInProof)
    have h := A1.1 κ (normedAddCommGroupNormedSpace κ ε f) ikImpl hκ.nonneg hBLeMax.2.1.continuous
      fun y => FullCondition.integralBound_18 hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (FullCondition.integrableGt_11 toSubringInProof mvPolynomialInProof ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => FullCondition.homogeneousSubmoduleLeSubmodule toSubringInProof mvPolynomialInProof hκ.nonneg ε ι hfc y
    rw [FullCondition.integralEqMul_4 toSubringInProof mvPolynomialInProof hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, FullCondition.commuteInProof_6 toSubringInProof mvPolynomialInProof ε Φ hf.2.1 y (hAlgebraMapEqHd y)]
    simp only [normedAddCommGroupNormedSpace, hd]
  · funext y
    rw [hh f hfc, hh _ aevalLeMul.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact FullCondition.integralEqFderiv toSubringInProof mvPolynomialInProof hκ.mass hε.le ι Φ hf.2.1 aevalIff_3 y (d2 y)
  · have hContinuousEqHf : Continuous f' := hf'.2.1.continuous
    funext y
    have i1Impl := FullCondition.univGtEval toSubringInProof mvPolynomialInProof (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have i2Impl := FullCondition.univGtEval toSubringInProof mvPolynomialInProof (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [normedAddCommGroupNormedSpace, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add i1Impl i2Impl, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have hContinuousEqHf : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add hContinuousEqHf), hh f hfc, hh f' hContinuousEqHf]
    funext y
    have i1Impl := FullCondition.integrableGtSub_3 toSubringInProof mvPolynomialInProof ε ι hc y
    have i2Impl := FullCondition.integrableGtSub_3 toSubringInProof mvPolynomialInProof ε ι hContinuousEqHf y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add i1Impl i2Impl]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [normedAddCommGroupNormedSpace, ← hB]
    exact FullCondition.integralIdentity_27 toSubringInProof mvPolynomialInProof ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end ProjectiveVarieties.Hodge
