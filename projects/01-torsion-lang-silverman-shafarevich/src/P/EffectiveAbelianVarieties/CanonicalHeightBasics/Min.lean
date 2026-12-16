import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.BasisFunDetToLin
set_option autoImplicit false

theorem CanonicalHeights.P.min : CanonicalHeights.LieSubCondition := fun _ M _ e s h => CanonicalHeights.P.FundamentalDomainPiBasisFunOneLtTheory.min M e s h
