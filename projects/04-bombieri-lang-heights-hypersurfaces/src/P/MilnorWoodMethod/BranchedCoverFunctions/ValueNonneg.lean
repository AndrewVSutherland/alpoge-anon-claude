import P.MilnorWoodMethod.BranchedCoverFunctions.FinsumMemAddDistribFinsumMemCongr
import P.MilnorWoodMethod.BranchedCoverFunctions.LogIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1}

omit [TopologicalSpace X] in
theorem sumNeZero_6 {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < sNeMass W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((detIdentityIff _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem sumBound_37 {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ detIdentity c * detIdentity v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem valueNonneg_263 (sh : FderivMvPolynomialCondition) (finsuppAntidiagIffDegree : TopologicalSpaceMvPolynomial) (hC : C.MvPolynomialEvalCondition) {B : X → ℝ} (hB : C.LinearIndependentCondition B)
    {δ : ℝ} (h : C.SpaceMvPolynomialCondition_2 B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := evalNeZero hC.1
  rw [← AddSubgroupRealCondition.sIdentity_13 ξ] at hξ
  obtain ⟨c, hc⟩ := sumNeZero_6 W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.MvPolynomialEvalCondition_3 fun x => ∑ j, c j * W j x :=
    sumGt_8 fun j _ => mulGt_5 (cGt_2 _) (hW j)
  obtain ⟨hdegImpl, hT⟩ := logIdentity_60 sh finsuppAntidiagIffDegree hC hw hξ hc
  refine unionSpaceIdentityLe sh hC hdegImpl h hT (c := Real.log (1 + detIdentity c)) fun z hz x hx => ?_
  have hNeInProof : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, hordle⟩ := hB x hx.1
  rw [hordle, ← Real.log_mul hpos.ne' (detIdentityPos c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 hNeInProof) 2) ((sumBound_37 c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
