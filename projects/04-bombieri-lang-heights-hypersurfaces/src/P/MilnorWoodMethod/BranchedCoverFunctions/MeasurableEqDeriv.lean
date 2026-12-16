import P.MilnorWoodMethod.RemovableSingularities.MeasurableEqENNReal

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetTsumEqZeroTheory
open Hyperbolic (Space detIdentity)

theorem continuousLinearMapEqNorm (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

theorem measurableEqDeriv {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O)
    (hf' : ∀ s ∈ O, deriv f s ≠ 0) {h : ℂ → ℝ≥0∞} (hh : ContinuousOn h O) :
    (Measurable fun z => ∑' s : ↥(O ∩ f ⁻¹' {z}), h s) ∧
      ∫⁻ z, ∑' s : ↥(O ∩ f ⁻¹' {z}), h s = ∫⁻ s in O, h s * ‖deriv f s‖ₑ ^ 2 := by
  have hd : ∀ s ∈ O, HasStrictDerivAt f (deriv f s) s := fun s hs =>
    (hf.analyticAt (hO.mem_nhds hs)).hasStrictDerivAt
  have hi : ∀ s ∈ O, ∃ V ∈ 𝓝 s, InjOn f V := fun s hs =>
    ⟨_, (hd s hs).eventually_left_inverse (hf' s hs), fun a ha b hb e => by
      rw [← ha.out, ← hb.out, e]⟩
  obtain ⟨hm, he⟩ := measurableEqENNReal volume hO.measurableSet
    (fun s hs => (hd s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ) hi hh.domRestrict.measurable
  refine ⟨hm, he.trans (lintegral_congr fun s => ?_)⟩
  rw [continuousLinearMapEqNorm, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, mul_comm]

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetTsumEqZeroTheory
