import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.TorsionIsOfFinAddOrder
set_option autoImplicit false

theorem CanonicalHeights.P.logLeFinrank (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) : CanonicalHeights.BinaryPolynomialTopCondition := fun T _ q _ p h =>
  ⟨CanonicalHeights.P.NormedAddCommGroupNormedSpace_2.low p.1 (ql T q p).1 h, CanonicalHeights.P.NormedAddCommGroupNormedSpace_2.logLeFinrank p.1 (ql T q p).1 h p.2 (ql T q p).2.1⟩
