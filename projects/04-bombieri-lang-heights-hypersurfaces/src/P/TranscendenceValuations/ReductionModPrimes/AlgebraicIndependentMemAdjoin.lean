import P.TranscendenceValuations.ReductionModPrimes.CharZeroFiniteDimensionalCondition
import P.TranscendenceValuations.SeparableDerivations.TotalDegreeMulOfIsDomainIsIntegrallyClosedIn
set_option autoImplicit false
namespace UniformBoundedness.ReductionModP
open Submodule
theorem spanBound : ValuationSubringVolumeCondition := fun _ _ _ _ _ _ _ _ _ x X s _ h k => submoduleMatrix_16.spanBound fun j => submoduleMatrix_16.ackMembership _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem algebraicIndependentMemAdjoin : CharZeroFiniteDimensionalCondition_2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => submoduleMatrix_16.algebraicIndependentMemAdjoin i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end UniformBoundedness.ReductionModP
