module
public import P.BombieriLangHeights.ExplicitHeights.PairCondition2
public import P.BombieriLangHeights.ExplicitHeights.PairCondition
public import P.BombieriLangHeights.ExplicitHeights.ExceptionalDistinctOneNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights

theorem pairCondition_2 : PairConditionValuationCondition := fun hF G =>
  ⟨PairConditionValuationCondition.pairCondition_3 hF G, fun _ => PairConditionValuationCondition.pairCondition_6 hF G,
    PairConditionValuationCondition.exceptionalDistinctOneNeZero_2 hF G⟩

end Arithmetic.ExplicitHeights
