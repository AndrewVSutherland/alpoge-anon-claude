import P.ShafarevichVarieties.EffectiveSzpiroAndCount.DomIntegralIdentityFinFaceData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces.EffectiveFormImpl

def ValuationSubringMvPolynomial : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → MvPolynomialSubtypeCondition O F → MvPolynomialSubtypeCondition O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure DegBoundPositionResidueData : Prop where
  Vleft : MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial
  Vright : PrimrecFactorialCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial → NumberFieldCardCondition_9 → ComputableNumberFieldCondition_2 → ComputableNumberFieldCondition_3
  MvPolynomialHasSumCondition : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → ValuationSubringMvPolynomial_5 → NumberFieldHeightOneSpectrum_3 → NumberFieldFinrankCondition_6 → DomIntegralIdentityFinFaceData

end SmoothHypersurfaces.EffectiveFormImpl
