import P.MilnorWoodMethod.BranchedCoverFunctions.FinrankEqMul

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem sumEqNcard_5 {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem hTUnion (hC : C.MvPolynomialEvalCondition) (hφ : C.SpaceMvPolynomialCondition_2 φ δ) (hψ : C.SpaceMvPolynomialCondition_2 ψ δ') :
    C.SpaceMvPolynomialCondition_2 (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (iffSumLog hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (iffSumLog hC.1).1 hψ
  refine (iffSumLog hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem smulApplySmulEqMul_7 (hC : C.MvPolynomialEvalCondition) (c : ℝ) (hφ : C.SpaceMvPolynomialCondition_2 φ δ) : C.SpaceMvPolynomialCondition_2 (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (iffSumLog hC.1).1 hφ
  refine (iffSumLog hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem spaceIdentityLog (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) : C.SpaceMvPolynomialCondition_2 C.α C.asIdealEqP := by
  refine (iffSumLog hC.1).2 ⟨0, 0, _, AddSubgroupRealCondition.spaceIdentity hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.detLogIff (fun _ => z), C.α x = ∑ᶠ _x ∈ C.detLogIff (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [SpaceMvPolynomialIsCoveringMapOnData.α, show C.p x = _ from hx.2, AddSubgroupRealCondition.detIdentityEqToLp]
  simp [h, sumEqNcard_5 (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem unionSpaceIdentityLe (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (hφ : C.SpaceMvPolynomialCondition_2 φ δ) (hψ : C.SpaceMvPolynomialCondition_2 ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.detLogIff (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine subNonposValueNonposLe hC.1 hφ hψ (hT.union (AddSubgroupRealCondition.spaceIdentity hC.1)) (c := C.asIdealEqP * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← sumEqNcard_5 hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem pullInProof_6 (hC : C.MvPolynomialEvalCondition) (hφ : C.SpaceMvPolynomialCondition_2 φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.ChartMvPolynomialChartAtSourceData π d) : (C.pull π).SpaceMvPolynomialCondition_2 (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := smulApplySmulEqMul_7 hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.detLogIff s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).detLogIff s = ⋃ x ∈ C.detLogIff s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.detLogIff s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    sumEqNcard_5 (hf x hx), ncard, hπ.2 x hx.1]
  simp

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
