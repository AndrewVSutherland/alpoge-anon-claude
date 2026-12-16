module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ComputableCondition

public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem squarefreePush : SquarefreeConditionCondition_5 := by
  intro hrunImpl m hm
  obtain ⟨i, hi, himImpl, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (hrunImpl m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold sInfSquarefree
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans himImpl⟩

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
