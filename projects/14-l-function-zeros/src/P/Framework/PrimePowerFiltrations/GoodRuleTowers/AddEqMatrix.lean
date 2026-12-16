module

public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
theorem addEqMatrix_2 {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [RadialMetricAction X]
    [IsCompleteCAT0 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (hvImpl : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ conePairing (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have muInProof : (0 : E) ∈ C := by simpa using hC 0 v hvImpl
  have hn : ∀ u ∈ C, radius (f u) = ‖u‖ := fun u hu => by
    rw [radius, ← h0, hf u hu 0 muInProof, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, conePairing (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [conePairing, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hvImpl w hw
  refine ⟨?_, hi v hvImpl w hw, fun a => ?_⟩
  · have hs : radius (f v ⊞₂ f w) = radius (f (v + w)) := by
      have hb := powEqMatrix (f v) (f w)
      rw [hn v hvImpl, hn w hw, hi v hvImpl w hw] at hb
      rw [hn _ hvw, ← sq_eq_sq₀ (valueNonneg _) (norm_nonneg _), hb, norm_add_sq_real]; ring
    refine wIdentity hs.ge (le_of_eq ?_)
    rw [hs, hn _ hvw, hi _ hvw v hvImpl, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · have ha := hC a v hvImpl
    have he := wIdentity (w := f ((a : ℝ) • v)) (x := a • f v) (y := 0) ?_ ?_
    · rwa [boxEqTop] at he
    · rw [boxEqTop, hn _ ha, valuationIdentity_3, hn v hvImpl, norm_smul, NNReal.norm_eq]
    · rw [boxEqTop, matrixEqZero, add_zero, valuationIdentity_3, matrixIdentity_2, hi _ ha v hvImpl, hn v hvImpl,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
end RadialMetricAction

end ArithmeticProofFramework
