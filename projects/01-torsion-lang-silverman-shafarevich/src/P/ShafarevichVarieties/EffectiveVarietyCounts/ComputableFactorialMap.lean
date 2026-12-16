import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.Gen
set_option autoImplicit false

namespace ProjectiveVarieties.C

theorem computableFactorialMap_2 : ConductorGenConditionEffectiveData → NumberFieldIsAlgClosureCondition_4 := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.searchInProof id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.searchInProof _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.searchInProof _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.searchInProof _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => hSqrtEqBy_5.rangeEqIdeal o.traceDual o.hull l p⟩
end ProjectiveVarieties.C
