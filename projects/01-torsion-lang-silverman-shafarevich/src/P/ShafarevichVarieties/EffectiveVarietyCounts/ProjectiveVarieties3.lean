import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
import P.ShafarevichVarieties.EffectiveVarietyCounts.RangeEqIdeal2

theorem ProjectiveVarieties.L.projectiveVarieties_31 : ProjectiveVarieties.C.ConductorGenConditionEffectiveData → ProjectiveVarieties.L.NumberFieldIsGaloisCondition_38 → ProjectiveVarieties.L.NumberFieldIsAlgClosureCondition_5 := fun o _ =>
  ⟨fun s => (1 + s.factorial + 2 + 1) * 4, ((o.searchInProof _ _).2 (Computable.succ.comp ((o.searchInProof _ _).2 ((o.searchInProof _ _).2
    (Computable.const 1) ((o.searchInProof _ _).2 Computable.id Computable.id).2.2.2).1 (Computable.const 2)).1)
      (Computable.const 4)).2.1, fun s _ _ _ _ _ _ _ _ p => ProjectiveVarieties.L.AlgebraicNumbersSubgroupCondition.rangeEqIdeal o.hull s p⟩
