import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.DegBoundPrimrec
set_option autoImplicit false

namespace UniformPoints.FiniteRangeIntermediateFieldTheory

theorem rel : UniformPoints.MvPolynomialCardCondition := ⟨_, ChevalleyMvPolynomialMvPolynomialTheory.aevalIdentity_5, fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => ChevalleyMvPolynomialMvPolynomialTheory.rangeEqIdeal hN X L ξ a b c h ha hb⟩

end UniformPoints.FiniteRangeIntermediateFieldTheory
