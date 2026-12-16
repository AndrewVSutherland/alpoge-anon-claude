import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ExistsEqCiSupOfFiniteTransEq
set_option autoImplicit false

theorem CanonicalHeights.P.totalDegreeEqAeval_2 : CanonicalHeights.PolynomialNatDegreeCondition := fun _ _ _ _ _ L _ _ _ _ c sumLeMul g valuationLeOne hn cg =>
  CanonicalHeights.P.SubmoduleLiftCondition.rangeEqIdeal sumLeMul (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 valuationLeOne hn cg
