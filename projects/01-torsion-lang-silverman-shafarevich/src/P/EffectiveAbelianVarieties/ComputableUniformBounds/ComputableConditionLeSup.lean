import P.EffectiveAbelianVarieties.ComputableUniformBounds.DimConditionValuationCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.HasFDerivAtIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt
import P.EffectiveAbelianVarieties.RiemannForms.DegGood
import P.EffectiveAbelianVarieties.ComputableUniformBounds.NumberFieldDimCondition6Mono

namespace ExplicitAbelianVarieties

theorem computableConditionLeSup (h : CMFieldPropertiesRangeSumCondition) : DimConditionValuationCondition := by
  refine ⟨fun _ => hasFDerivAtIdentity_2, fun ⟨e, C, algebraicIndependentIdentity⟩ => ?_, fun ⟨e, C, he, hC, algebraicIndependentIdentity⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C algebraicIndependentIdentity).1
    obtain ⟨D, -, p⟩ := computableCondition_3
    exact ⟨leSupMemRangeSuccIff computableCondition t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, computableCondition_24.1 (leSupMemRangeSuccIff computableCondition t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C algebraicIndependentIdentity).2 he hC
    exact ⟨primrecNatAdd_2 computableCondition t hM hC', computableCondition_24.2.1 (primrecNatAdd_2 computableCondition t hM hC'),
      computableCondition_24.2.2 M C' computableCondition_3 hM hC' t⟩

end ExplicitAbelianVarieties
