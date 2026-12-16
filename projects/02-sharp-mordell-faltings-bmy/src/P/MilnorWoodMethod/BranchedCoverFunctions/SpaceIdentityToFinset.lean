import P.MilnorWoodMethod.BranchedCoverFunctions.SumLeC
import P.MilnorWoodMethod.BranchedCoverFunctions.SumLeC2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

open ExistsBoundOfContinuousOnSelfMemTheory AddSubgroupRealCondition in
theorem spaceIdentityToFinset : ArithmeticCondition_545 := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => sumIdentity_282 sh hC h hb⟩
  have hZImpl := spaceIdentity hC.1
  have hβ : ∀ i b, β i = some b → b ∈ hZImpl.toFinset := fun i b hb => hZImpl.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset hZImpl.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone hZImpl.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := sumLeC_4 A (-∑ i, a i) hZImpl
    (fun b hb => hZImpl.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.detLogIff (fun _ => z), φ x)
    (fun K hK hd => sumLeC_6 sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [elimInProof_11, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        existsElimLog h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [elimInProof_11, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        existsElimLog h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (sIdentity_13 s ▸ h0)
  rwa [sIdentity_13, ← detIdentityEqToLp] at h1

end Arithmetic.MilnorWood.BranchedCoverAnalysis
