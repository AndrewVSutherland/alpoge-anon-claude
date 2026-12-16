import P.MilnorWoodMethod.BranchedCoverFunctions.PullCoeffCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace BijOnFiniteOfEncardEqCoeTheory

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π : X' → X}

theorem sumGt_61 (hπ : U.ChartMvPolynomialChartAtSourceData π d) {f : X' → ℂ} (hf : (U.pull π).OpensDifferentiableAtToMulData f) :
    U.OpensDifferentiableAtToMulData fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := xIdentity_42 hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have hO' : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have circleMapInProof_4 : ∀ z, (U.pull π).IsOpenDifferentiableOnCondition (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨hO', (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.bIdentity_4 z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (circleMapInProof_4 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => sumIdentity_210 (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (hO'.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem pullEqSum_4 (g : X' → ℝ≥0∞) : (U.pull π).eNNRealLeMetric g = U.eNNRealLeMetric fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).detLogIff ξ = ⋃ x ∈ U.detLogIff ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.detLogIff ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem finiteOfEncardEqCoePreimageComp (hπ : U.ChartMvPolynomialChartAtSourceData π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).ChartMvPolynomialChartAtSourceData ϖ e) : U.ChartMvPolynomialChartAtSourceData (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨isCoveringMapOnDistinct hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, encardIdentity_2 (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end BijOnFiniteOfEncardEqCoeTheory

theorem pullSumGt : ArithmeticAbelianHeightsCondition_54 := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨BijOnFiniteOfEncardEqCoeTheory.pullInProof_7 hU hπ, BijOnFiniteOfEncardEqCoeTheory.pullEqDegree sh hU hπ, fun _ => BijOnFiniteOfEncardEqCoeTheory.pullInProof_3 hπ,
    fun _ => BijOnFiniteOfEncardEqCoeTheory.pullInProof_5 hπ, fun _ => BijOnFiniteOfEncardEqCoeTheory.pullInProof_10 hπ,
    fun _ => BijOnFiniteOfEncardEqCoeTheory.pullInProof_8 hπ, fun _ => BijOnFiniteOfEncardEqCoeTheory.sumGt_61 hπ, BijOnFiniteOfEncardEqCoeTheory.pullEqSum_4,
    fun _ _ hd => BijOnFiniteOfEncardEqCoeTheory.pullCoeffCondition hπ hd, fun _ _ _ _ => BijOnFiniteOfEncardEqCoeTheory.finiteOfEncardEqCoePreimageComp hπ⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
