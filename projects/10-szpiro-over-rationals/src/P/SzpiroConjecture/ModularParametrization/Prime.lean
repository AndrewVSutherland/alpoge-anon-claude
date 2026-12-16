module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open AbcStatement

theorem primeInProof_15 : CorollariesCondition_179 := by
  intro filterInProof_55 hBad W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (filterInProof_55 W p h).1, fun h => (hBad W p h).1⟩

end Corollaries
