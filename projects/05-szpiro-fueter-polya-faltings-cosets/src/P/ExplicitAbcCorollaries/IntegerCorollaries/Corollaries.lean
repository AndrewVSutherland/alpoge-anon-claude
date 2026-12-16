module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

theorem corollariesInProof_284 : CorollariesCondition_138 := by
  intro hradImpl
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← hradImpl]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [hradImpl]
    exact hK a b c ha hb hc hab

end Corollaries
