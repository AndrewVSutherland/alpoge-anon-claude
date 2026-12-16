import P.MilnorWoodMethod.CoverReprojections.NormIdentity
import P.MilnorWoodMethod.CoverReprojections.MeasurableDomRestrict

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace MeasurableSetMeasurableSetTheory

private theorem disjointedIdentity {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end MeasurableSetMeasurableSetTheory

open MeasurableSetMeasurableSetTheory in
theorem measureBorelize : ArithmeticCondition_523 := by
  intro sh measureInProof_2 _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, hNo, hNBound_5, hN⟩ := spaceNeZero sh measureInProof_2 hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (hNo k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := sepSubsetSubset h
  have hstrictImpl : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have hJImpl : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hJImpl.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have iteratedPreimage : ∀ k, V.eNNRealLeMetric ((disjointed N k).indicator g) =
      U.eNNRealLeMetric ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := normIdentity_60 h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (ordIdentity fun x hx => ?_).trans (key.trans (ordIdentity fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.eNNRealLeMetric g = V.eNNRealLeMetric fun x => ∑' k, (disjointed N k).indicator g x :=
        ordIdentity fun x hx => (disjointedIdentity g (hNBound_5 hx)).symm
    _ = ∑' k, V.eNNRealLeMetric ((disjointed N k).indicator g) :=
        sumIdentity_245 measureInProof_2 h.1 fun k => measurableDomRestrict (hA k) (hg.mono inter_subset_right)
    _ = U.eNNRealLeMetric fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr iteratedPreimage,
          sumIdentity_245 measureInProof_2 hU.1 fun k => measurableDomRestrict (hA k) (hF.mono (hstrictImpl k))]
    _ = _ := lintegralCongrAeFilterUpwardsEq (volumeEqZero_2 sh hU h) fun x hx =>
        disjointedIdentity _ (hNBound_5 (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end Arithmetic.MilnorWood.BranchedCoverAnalysis
