import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.IsCoveringMapOnDistinct

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.BijOnFiniteOfEncardEqCoeTheory
open Hyperbolic (Space detIdentity)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π : X' → X}

theorem pullInProof_7 (hU : U.MvPolynomialEvalCondition) (hπ : U.ChartMvPolynomialChartAtSourceData π d) : (U.pull π).MvPolynomialEvalCondition := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := isCoveringMapOnDistinct (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem pullEqDegree (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (hπ : U.ChartMvPolynomialChartAtSourceData π d) : (U.pull π).asIdealEqP = d * U.asIdealEqP := by
  obtain ⟨ξ, hξ⟩ := evalNeZero hU.1
  rw [← (sh n X' _ (pullInProof_7 hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := encardIdentity_2 (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).detLogIff ξ = π ⁻¹' U.detLogIff ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem compContinuousOnCompApply (hπ : U.ChartMvPolynomialChartAtSourceData π d) {O : Set (Space n)} {σ : Space n → X'} (h : (U.pull π).IsOpenDifferentiableOnCondition O σ) :
    U.IsOpenDifferentiableOnCondition O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem pullInProof_3 (hπ : U.ChartMvPolynomialChartAtSourceData π d) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) : (U.pull π).OpensDifferentiableAtToMulData (f ∘ π) :=
  fun O _ h => hf O _ (compContinuousOnCompApply hπ h)

theorem pullInProof_5 (hπ : U.ChartMvPolynomialChartAtSourceData π d) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) : (U.pull π).MvPolynomialEvalCondition_3 (f ∘ π) := by
  obtain ⟨differentiableAtGtTop, a, C, h⟩ := hf
  exact ⟨pullInProof_3 hπ differentiableAtGtTop, a, C, fun z hz => h _ hz⟩

theorem pullInProof_10 (hπ : U.ChartMvPolynomialChartAtSourceData π d) {B : X → ℝ} (hB : U.LinearIndependentCondition B) : (U.pull π).LinearIndependentCondition (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => pullInProof_5 hπ (hW i), fun z hz => h _ hz⟩

theorem pullInProof_8 (hπ : U.ChartMvPolynomialChartAtSourceData π d) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) : (U.pull π).ContinuousOnClosedBallCondition (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (pullInProof_10 hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem pullCoeffCondition (hπ : U.ChartMvPolynomialChartAtSourceData π d) {V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hd : 0 < d) (hV : U.CoeffCondition_4 V J)
    (hm : ∀ f, (U.pull π).MvPolynomialEvalCondition_3 f → (V.pull π).MvPolynomialEvalCondition_3 f) : (U.pull π).CoeffCondition_4 (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, mvPowerSeriesPderiv, hp⟩, -, hJImpl, hJ₀, hdetImpl⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := mvPowerSeriesPderiv ▸ sep_subset _ _
  have hMonoIdentity_18 : V.ChartMvPolynomialChartAtSourceData π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨pullInProof_7 hs hMonoIdentity_18, ?_, ⟨h ∘ π, pullInProof_5 hπ hh, ?_, fun i => ?_⟩, hm, pullInProof_5 hMonoIdentity_18 hJImpl,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => hdetImpl O _ (compContinuousOnCompApply hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, hMonoIdentity_18.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [mvPowerSeriesPderiv]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, pullInProof_5 hπ hf, fun z hz => he _ hz⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis.BijOnFiniteOfEncardEqCoeTheory
