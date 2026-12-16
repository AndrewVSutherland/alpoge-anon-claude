import P.MilnorWoodMethod.CoverReprojections.LocallyCompactSpace
import P.MilnorWoodMethod.CoverReprojections.IsOpenPosMeasure

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace DomRestrictMapNhdsSubtypeValTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

omit [TopologicalSpace X] in
private theorem sumLeSumOfSubsetOfNonnegLogNonnegLe {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.eNNRealLeMetric g ≤ U.eNNRealLeMetric h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem mulIdentity_92 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.eNNRealLeMetric (fun x => c * g x) = c * U.eNNRealLeMetric g := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem normBoundInProof_171 (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurableGtNorm (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem submoduleEqAlgebraMap_3 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.specialisesLeLogHeight w) : Set (X → ℂ)) = U.specialisesLeLogHeight w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨cGt_3 0, fun _ _ => rfl, by simp [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric]⟩
  | add f g _ _ hf hg =>
    refine ⟨addGt_15 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.eNNRealLeMetric (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.eNNRealLeMetric (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := sumLeSumOfSubsetOfNonnegLogNonnegLe fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (normBoundInProof_171 _ _) _
      _ = 2 * (U.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * w x) + U.eNNRealLeMetric fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [mulIdentity_92 ENNReal.ofNat_ne_top]
          simp only [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric, ENNReal.tsum_add]
          rw [lintegral_add_left (measurableGtSum sh hU (measurableGtNorm sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨hfMulApply (cGt_3 c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [mulIdentity_92 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem submoduleSpanInProof_47 (φ : X → ℝ) : (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm φ) : Set (X → ℂ)) = U.isBoundedAtImInftyGtModularForm φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨cGt_3 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, rEqZero, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨addGt_15 hf hg, fun x hx => by simp [rEqZero x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, rEqZero, C, hC⟩ := hf
    refine ⟨hfMulApply (cGt_3 c) hf, fun x hx => by simp [rEqZero x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem eNNRealLtTop (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) :
    U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (Space n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (Space n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Space n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (sumLeSumOfSubsetOfNonnegLogNonnegLe fun x => ?_) ((integralBound_19 sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [SpaceMvPolynomialIsCoveringMapOnData.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (detIdentityPos _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [normLeDetIdentity (U.p x)]

end DomRestrictMapNhdsSubtypeValTheory

open DomRestrictMapNhdsSubtypeValTheory in
theorem unfoldLintegralConstMul : ArithmeticCondition_525 := by
  intro sh n X _ U hU
  refine ⟨⟨t2SpaceInProof hU, secondCountableTopologyInProof sh hU, locallyCompactSpaceInProof hU, ?_⟩,
    fun w hw => submoduleEqAlgebraMap_3 sh hU hw, submoduleSpanInProof_47, eNNRealLtTop sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := univEqENNReal_2 sh hU
  exact ⟨μ, isLocallyFiniteMeasureInProof sh hU hμ, isOpenPosMeasureInProof sh hU hμ,
    fun g hg => ⟨measurableGtSum sh hU hg, hμ g hg⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
