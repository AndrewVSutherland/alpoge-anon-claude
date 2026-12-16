module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem hcompleteHcode (hcompleteInProof : AevalIdentityCondition_4) (hnfImpl : MvPolynomialAevalIdentityCondition)
    (hsep : IsNoetherianRingIdealCondition) (hzeroImpl : IdealMvPolynomialCondition_42)
    (transcendentalAlgebraMap_9 : CharZeroLamCondition_3) (hdom : IsDomainCharZeroCondition_6)
    (hshapeImpl : OfListCondition_2) (hlinImpl : MvPolynomialVarsCondition_2)
    (hcompleteInProof_2 : MvPolynomialDegreeOfCondition) (hsatImpl : OfListCondition_5)
    (hcert : OfListCondition_3) (hcode : OfListCondition_4)
    (hcomplete : OfListCondition) : DeltaFoldrCondition :=
  hcomplete hcompleteInProof hnfImpl
    (hcode hcompleteInProof hnfImpl (hcert hsep hzeroImpl (hshapeImpl transcendentalAlgebraMap_9 hdom) (hsatImpl hlinImpl hcompleteInProof_2)))

end Arithmetic.AbelianHeights
