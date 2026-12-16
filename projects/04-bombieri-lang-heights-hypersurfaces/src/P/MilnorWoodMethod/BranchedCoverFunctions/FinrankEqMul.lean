import P.MilnorWoodMethod.BranchedCoverFunctions.MeromorphicAtGtMvPolynomial
import P.MilnorWoodMethod.RemovableSingularities.ValueNonpos

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem iffSumLog (hΔ : C.Δ ≠ 0) : C.SpaceMvPolynomialCondition_2 φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.detLogIff (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (AddSubgroupRealCondition.spaceIdentity hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [AddSubgroupRealCondition.detIdentityEqToLp] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.detLogIff (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (AddSubgroupRealCondition.sIdentity_13 s).symm⟩
    rw [AddSubgroupRealCondition.detIdentityEqToLp]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem subNonposValueNonposLe (hΔ : C.Δ ≠ 0) (hφ : C.SpaceMvPolynomialCondition_2 φ δ) (hψ : C.SpaceMvPolynomialCondition_2 ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.detLogIff (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.detLogIff (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (iffSumLog hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (iffSumLog hΔ).1 hψ
  refine sub_nonpos.1 (valueNonpos_18 (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem finrankEqMul (hΔ : C.Δ ≠ 0) (h : C.SpaceMvPolynomialCondition_2 φ δ) : C.transcendentalEqFinrank φ = δ := by
  have hsetImpl : {δ' | C.SpaceMvPolynomialCondition_2 φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (subNonposValueNonposLe hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (subNonposValueNonposLe hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [SpaceMvPolynomialIsCoveringMapOnData.transcendentalEqFinrank, hsetImpl, csSup_singleton]

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MetricSumSubIndexTheory
