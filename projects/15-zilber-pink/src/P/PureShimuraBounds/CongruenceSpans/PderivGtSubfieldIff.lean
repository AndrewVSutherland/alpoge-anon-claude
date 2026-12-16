import P.PureShimuraBounds.CongruenceSpans.ElimEquivFinGt
import P.PureShimuraBounds.CongruenceSpans.ElimEquivFinMem
import P.PureShimuraBounds.CongruenceSpans.SubringTotalDegree

set_option autoImplicit false
namespace PureShimuraBounds.M
open PureShimura
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem aevalIdentityPush (c1 : IntegralAffineCharts.MvPolynomialAlgebraicNumbers) (c2 : IntegralAffineCharts.C2Impl) (c3Impl : IntegralAffineCharts.fEqFinrank) (ofNatCond : IntegralAffineCharts.logHeightDistinct) (ofNatCond_2 : IntegralAffineCharts.matrixLeSubmodule) (dvdRflAlg : IntegralAffineCharts.evalNeEvalEval) (dvdRflMk : IntegralAffineCharts.xMemCard) (htFinrankBound : IntegralAffineCharts.derivativeEqSubmodule) (mkHu : IntegralAffineCharts.CardMvPolynomialCondition)
    (inj : IntegralExpansions.ValuationSubringAevalCondition) (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (star : MBImpl.CharZeroIsAlgClosedCondition_4) (colIdentity : MBImpl.AlgRationalPointCondition) (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (pderivGt : HeckeFrobenius.matrixInProof_72) (off : IntegralAffineCharts.BinaryPolynomialTotalDegreeCondition) (sumMemMap : IntegralAffineCharts.SubMembershipIsFormCondition) (a1 : IntegralAffineCharts.submoduleMatrix_10)
    (a3 : IntegralAffineCharts.BallEncardCondition) (etaleLamSubringIdentity : PureShimura.AutomorphicModel.ValuationRationalPointCondition) (existsCastSubmatrix : C.LiePlaceMaxCondition) (g : submoduleCompletion F) (primeInProof : ExistsSingleSubringCondition S) (all : PrimeValuationSubringCondition_2 F S) (submoduleFiniteDimensional : AlgSubfieldCondition F) (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2 F S) (subEqMul : SubringExistsSingleCondition F S)
    (rationalPointEqOne : LieMvPolynomialCondition_4 F) (a2 : submoduleMatrix_4 F S) (nm : isLeftIsRight F S) (existsUnivIdentityConvLhs : SubringMatrixConditionCondition F) (smImpl : MatrixCondition_3 F S) (ackBound_2 : C.SubringFactorialCondition F) : MvPolynomialSubgroupCondition_3 (casesZero F) S :=
  IntegralAffineCharts.elimRangeIdentity g c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg dvdRflMk htFinrankBound mkHu inj existsCastSubmatrix (IntegralAffineCharts.aLeCard.elimEquivFinGt g powDvdIdeal star colIdentity normedFieldEqNorm pderivGt off sumMemMap a1 a3 etaleLamSubringIdentity primeInProof all submoduleFiniteDimensional colIdentityIntegrableGt subEqMul rationalPointEqOne a2 nm existsUnivIdentityConvLhs smImpl ackBound_2)
theorem pderivGtSubfieldIff (pderivGt : HeckeFrobenius.matrixInProof_72) (g : submoduleCompletion F) (subfieldIff : SubgroupMvPolynomialCondition F S) (factorialBoundIdentity : ElimMvPolynomialCondition F S) (sp : MeasurableSpaceMeasureCondition_3 F S) (submoduleEqM : QuotientSetoidCarrier F S) (evalEqZero_3 : MvPolynomialSubgroupCondition_3 F S) (phi : MvPolynomialAevalCondition_5 F S) :
    X.CharZeroCardCondition (casesZero F) S := MulSemiringActionCarrier.elimEquivFinMem g pderivGt subfieldIff factorialBoundIdentity sp submoduleEqM evalEqZero_3 phi
end PureShimuraBounds.M
