module
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights2
public import P.ThetaIntegralModels.KrullDimension.InfiniteIsDomainCondition
public import P.ThetaIntegralModels.GenericSmoothness.ANeIsUnit
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition4
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition3
public import P.ThetaIntegralModels.KrullDimension.HquotExistsFiniteInjAlgHomOfFg
public import P.ThetaIntegralModels.KrullDimension.IsPrimeIsIntegrallyClosed
public import P.ThetaIntegralModels.KrullDimension.RingKrullDimSubmodule
public import P.ThetaIntegralModels.KrullDimension.SubspaceExistsEqTopOfIUnionEqUniv
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights4
public import P.ThetaIntegralModels.KrullDimension.MvPolynomialFractionRing
public import P.ThetaIntegralModels.KrullDimension.ToFieldGradeZero
public import P.ThetaIntegralModels.KrullDimension.ExistsFiniteInjAlgHomOfFg
public import P.ThetaIntegralModels.KrullDimension.IsNoetherianRingFiniteType
public import P.ThetaIntegralModels.KrullDimension.DecomposeSupport
public import P.ThetaIntegralModels.KrullDimension.FiniteTypeMvPolynomial
public import P.ThetaIntegralModels.KrullDimension.FaithfulSMulFaithfulSMulIffAlgebra
public import P.ThetaIntegralModels.KrullDimension.IsAssociatedPrimeIffAssociated
public import P.ThetaIntegralModels.KrullDimension.InjectiveAlgebraMap
public import P.ThetaIntegralModels.KrullDimension.IdealExistsLeMaximal
public import P.ThetaIntegralModels.KrullDimension.NatDegreePolynomial
public import P.ThetaIntegralModels.KrullDimension.AssociatedPrimesFinite
public import P.ThetaIntegralModels.KrullDimension.SmulEqMulLinearCombination
public import P.ThetaIntegralModels.KrullDimension.HflatIdeal
public import P.ThetaIntegralModels.KrullDimension.ValueHframe
public import P.ThetaIntegralModels.KrullDimension.MatrixCondition
public import P.ThetaIntegralModels.KrullDimension.IdealSpan
public import P.ThetaIntegralModels.KrullDimension.SubmoduleQuotient

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

theorem arithmeticAbelianHeights_218 : CharZeroIsDomainCondition_2 :=
  arithmeticAbelianHeights_191 existsFiniteInjAlgHomOfFg
    isNoetherianRingFiniteType

theorem idealSpan_47 : IdealSpanCondition_13 :=
  arithmeticAbelianHeights_162 natDegreePolynomial
    idealSpan_29

theorem arithmeticAbelianHeights_246 : IsDomainIsNoetherianRingCondition_3 :=
  arithmeticAbelianHeights_228 isAssociatedPrimeIffAssociated
    isPrimeIsIntegrallyClosed

theorem arithmeticAbelianHeights_63 : InfiniteIsDomainCondition_2 :=
  associatedPrimesIdeal arithmeticAbelianHeights_246 associatedPrimesFinite
    subspaceExistsEqTopOfIUnionEqUniv

theorem arithmeticAbelianHeights_269 : IsSMulRegularIdealCondition_2 :=
  arithmeticAbelianHeights_178 smulEqMulLinearCombination injectiveAlgebraMap_10

theorem arithmeticAbelianHeights_85 : IsDomainFiniteTypeCondition_4 :=
  arithmeticAbelianHeights_204 idealExistsLeMaximal faithfulSMulFaithfulSMulIffAlgebra_3
    hquotExistsFiniteInjAlgHomOfFg ringKrullDimSubmodule

theorem decomposeSupport_2 : InfiniteIsDomainCondition_3 :=
  arithmeticAbelianHeights_205 decomposeSupport
    toFieldGradeZero

theorem arithmeticAbelianHeights_255 : IsDomainFiniteTypeCondition_6 :=
  fun D R _ _ _ _ _ => AwayLocalizationTheory.aNeFlat D R

theorem arithmeticAbelianHeights_263 : IsDomainFiniteTypeCondition_9 :=
  fun D _ _ _ _ _ _ _ hg => AwayLocalizationTheory.aNeIsUnit (A := D) hg

theorem arithmeticAbelianHeights_285 : IsDomainFiniteTypeCondition_8 :=
  fun D _ _ _ _ _ _ _ h => AwayLocalizationTheory.aNeIsUnit_2 (A := D) h

theorem hflatIdeal : IsDomainIsNoetherianRingCondition_2 :=
  arithmeticAbelianHeights_177 arithmeticAbelianHeights_255 arithmeticAbelianHeights_263 arithmeticAbelianHeights_285
    hflatIdeal_2

theorem hflatIdeal_3 : IsDomainIsNoetherianRingCondition_5 :=
  arithmeticAbelianHeights_195 hflatIdeal arithmeticAbelianHeights_269

theorem submoduleQuotient_2 : IdealMvPolynomialCondition_33 :=
  mvPolynomialFractionRing_6 arithmeticAbelianHeights_218
    (finiteTypeMvPolynomial arithmeticAbelianHeights_218 submoduleQuotient)

theorem valueHframeSubmoduleQuotient (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (heightOneSpectrum_37 : ε → ℕ) (hA : MatrixSiegelCondition g M E heightOneSpectrum_37) : IdealMvPolynomialCondition_73 g M :=
  arithmeticAbelianHeights_171 matrixCondition_63 valueHframe submoduleQuotient_2 g M ε
    E heightOneSpectrum_37 hA

theorem arithmeticAbelianHeights_32 (h : FramePolynomialCondition_2) : Arithmetic.AbelianHeights.ArithmeticAbelianHeightsCondition_30 :=
  arithmeticAbelianHeights_104 h

end Arithmetic.AbelianHeights.SubringCarrier
