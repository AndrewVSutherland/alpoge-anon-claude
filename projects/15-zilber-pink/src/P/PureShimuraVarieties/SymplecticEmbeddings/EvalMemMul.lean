import P.SpecialClosureComplexity.AdicGaloisRepresentations.Step
import P.PureShimuraVarieties.SymplecticEmbeddings.AddBoundLieClosure
import P.PureShimuraVarieties.SymplecticEmbeddings.LePrimeFactors
import P.PureShimuraVarieties.SymplecticEmbeddings.ForallMemSupToEnd
import P.PureShimuraVarieties.RootsAndWeights.LieSubmoduleMapLie
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CenterInvariant
import P.PureShimuraVarieties.SymplecticEmbeddings.Small
import P.PureShimuraVarieties.SymplecticEmbeddings.ScalarColumnImage
import P.PureShimuraVarieties.SymplecticEmbeddings.EventuallyImpMatrix
import P.PureShimuraVarieties.SymplecticEmbeddings.FactorialDet
import P.PureShimuraVarieties.SymplecticEmbeddings.BinaryPolynomial
import P.PureShimuraVarieties.SymplecticEmbeddings.BinaryPolynomial2
import P.PureShimuraVarieties.SymplecticEmbeddings.MatrixDet
import P.PureShimuraVarieties.SymplecticEmbeddings.MemOfLeIsKilling
import P.PureShimuraVarieties.SymplecticEmbeddings.SubringPadicAlgCl
import P.PureShimuraVarieties.SymplecticEmbeddings.MapLieAddHom
import P.PureShimuraVarieties.SymplecticEmbeddings.PolynomialAlgebraLemmas
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraMulKroneckerMul
import P.PureShimuraVarieties.SymplecticEmbeddings.IsUnitGtElim

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl.ForAllDataInProof

theorem rangeIdentity_2 (dyn : Lie.MatrixCartanMatrixCondition) (matrixEqAeval : Lie.MatrixCondition_9) (minpolyIdentity : Lie.CharZeroCardCondition) : NumberFieldSubringCondition := W.finrankStrongInductionOn_2 binaryPolynomial_4 (X.binaryPolynomial_5 W.addLeMax_2 W.injectiveScalarColumnImage dyn matrixEqAeval minpolyIdentity)
theorem evalMemMul {S : EvenAevalIdentityValuationData} (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (dynInProof : SiegelModularVarieties.LieSubmoduleCondition) (dimInProof_3 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition) (dynInProof_2 : SiegelModularVarieties.LieValuationPrimesCondition) (dimInProof_5 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3)
    (mulVecLinArithmeticAction : SiegelModularVarieties.SymplecticGroupSubDepCondition) (colLeSpan : SiegelModularVarieties.ContainsSpecialLinearCardCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition) (invEqRightInvEIdentityEq : SiegelModularVarieties.ToRCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (coreInProof_11 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach)
    (dyn : Lie.MatrixCartanMatrixCondition) (matrixEqAeval : Lie.MatrixCondition_9) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (coeffIffRange : CoreConditionCondition) (cjImpl : LieValuationPrimesCondition_2)
    (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (s0 : AdelicGaloisAction.DerivationCondition_3) (f3Impl : AdelicGaloisAction.hscalarImpl) (m0 : AdelicGaloisAction.modelInProof_2) (k : AdelicGaloisAction.K) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (pc : AdelicGaloisAction.submoduleInProof_14)
    (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (en : Top.MatrixSubmoduleCondition_3) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (sep : SpecialPointFrobenius.PolynomialNatDegreeCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition) (ord : SpecialPointFrobenius.BasisIntermediateFieldCondition S)
    (natDegreeBound : GaloisRepresentations.PrimeMatrixCondition_6) (ne : SpecialClosureComplexity.MvPolynomialCharZeroCondition) (oneLtValuation : GaloisRepresentations.NumberFieldMvPolynomialCondition_2) (chartAtEqFderiv : E.EqvSymCondition → GaloisRepresentations.SubmoduleFiniteDimensionalCondition) (fullCondition_65 : GaloisRepresentations.NumberFieldMatrixCondition) (submoduleBound_3 : GaloisRepresentations.MatrixPrimeCondition) (log : SpecialClosureComplexity.EncArrCondition) (fullCondition_66 : GaloisRepresentations.CenLieCondition)
    (powMemIdeal : GaloisRepresentations.MatrixIsIntegralCondition) (mk : GaloisRepresentations.SubalgebraPrimeCondition_3) (x : SpecialClosureComplexity.Ext S) (rk : SpecialClosureComplexity.SubalgebraPrimeCondition_2 S) (mvPolynomialSubring : E.subalgebraInProof_25 S) (submoduleInProof_218 : SubgroupZModYUConditionCondition S) (gen : SubgroupZModDerivationCondition S) : Top.SubmoduleCondition_17 S :=
  subringInProof_7.topSubmoduleCondition_2 natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x a2 log fullCondition_66 powMemIdeal mk W.addLeMax_2 W.isKillingDerivedSeries (rangeIdentity_2 dyn matrixEqAeval x.lie.2.2.1) haveICharZeroOfInjectiveAlgebraMap unfoldLinearMap (W.fderivLeNonnegative submoduleZMod_5.haveIIsKillingOfEq) valuationSubringNormIdentity
    (idealMvPolynomial_6.mprInProof a2) (SymplecticEmbeddings.isNonarchimedeanIff W.addLeMax_2 a2 addBound_3 dimInProof_2) (SymplecticEmbeddings.isUnitGtElim l1 l2Impl logLeMul dynInProof dimInProof_3 dynInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan base a1 invEqRightInvEIdentityEq dbImpl coreInProof_11 f1) coeffIffRange submoduleInProof_36 cjImpl primeInProof t1 en s0
    (A.selSubDep haveICharZeroOfInjectiveAlgebraMap valuationSubringNormIdentity univPiFinset charPIsLocalRing_2 sep auImpl fin S ord) rk mvPolynomialSubring submoduleInProof_218
    (PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3.addBoundLieClosure_2 valuationSubringNormIdentity lv addBound_3 dimInProof_2 lieClosure c2 c3Impl f3Impl m0 k addBound_2 canonicalHeights_4 pc univPiFinset oneLtLog sep auImpl fin valuationLtOne S) gen (intermediateFieldAlgebraicNumbers_2.factorialBoundSubset S) (extCondition_2 S)
    (Ab.evalIdentityGen l1 l2Impl base a1 dbImpl coreInProof_11 f1 addBound_3 dimInProof_2 t1 S) (binaryPolynomial_13 S)

end PureShimura.BinaryPolynomialImpl.ForAllDataInProof
