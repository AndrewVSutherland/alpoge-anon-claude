module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.BombieriLangHeights.ExplicitHeights.ExistsElim2

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights

theorem existsElim : PairLiftCondition := fun P m k N f hf =>
  PairLiftCondition.existsElim_2 P m k N f hf

end Arithmetic.ExplicitHeights
