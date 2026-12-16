import P.PureShimuraVarieties.SymplecticEmbeddings.EvalMemMul
import P.PureShimuraVarieties.SymplecticEmbeddings.Gen
import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule4
import P.PureShimuraVarieties.SymplecticEmbeddings.MuTendstoPiNhds
import P.PureShimuraVarieties.SymplecticEmbeddings.CardFactorial
import P.PureShimuraVarieties.SymplecticEmbeddings.MvPolynomialIdentity
import P.PureShimuraVarieties.SymplecticEmbeddings.PadicAlgClEquiv
import P.PureShimuraVarieties.SymplecticEmbeddings.IMemRules
import P.PureShimuraVarieties.SymplecticEmbeddings.RulesMatrix
import P.PureShimuraVarieties.SymplecticEmbeddings.Module
import P.PureShimuraVarieties.SymplecticEmbeddings.NegMulNegNegMul
import P.PureShimuraVarieties.SymplecticEmbeddings.IntNormEqZpowNegValuation
import P.PureShimuraVarieties.SymplecticEmbeddings.ValuationSubringIffValuation
import P.PureShimuraVarieties.SymplecticEmbeddings.Low
import P.IntegralShimuraModels.EtaleCompletions.BasicOpenSubsetUnramifiedLocusIffResidue

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl.ForAllDataInProof
open SymplecticEmbeddings

theorem submoduleInProof_218 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (red : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (s4Impl : SiegelModularVarieties.mvPolynomialInProof_18) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (base : SiegelModularVarieties.SubringBaseCondition)
    (a1 : SiegelModularVarieties.FromBlocksUCondition) (a3 : SiegelModularVarieties.CoreConditionToRCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (elimMono : CoreConditionSubmoduleCondition)
    (S : EvenAevalIdentityValuationData) : SubgroupZModYUConditionCondition S := fun _ _ coeffIffRange submoduleInProof_36 =>
  have tendstoGtAtTop := hMap_21.subringEqValuationSubring l1
  have r1 := hMap_21.rulesMatrix l1 addBound_3
  SymplecticEmbeddings.submoduleInProof_218 l1 l2Impl red s1 s3Impl s4Impl cardGt base a1 dbImpl c2 f1 elimMono r1 (hMap_21.negMulNegNegMul (hMap_21.relativeInequalityAtMono l1)) (subgroupInProof_12.cardFactorial_17 l1 dimInProof_2 tendstoGtAtTop r1) (MvPolynomialTotalDegreeCondition_6.mvPolynomialIdentity_8 a2 l1 addBound_3 dimInProof_2 tendstoGtAtTop r1)
    (padicAlgClEquiv l1 tendstoGtAtTop r1 (hMap_21.relativeInequalityAtMono l1)) (CastNeOneIsOpenSphereTheory.equivPerm_5 r1 (B2Impl.existsMvPolynomialTotalDegree IntegralAffineCharts.ProjectiveVarietiesCondition_5.mulEqSubring) valuationSubringNormIdentity) S (FactPrimeTwoIntroLeftTheory.cjImpl a1 a3 univPiFinset coeffIffRange submoduleInProof_36 r1 S)
theorem all {S : EvenAevalIdentityValuationData} (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (dynInProof : SiegelModularVarieties.LieSubmoduleCondition) (dimInProof_3 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition) (dynInProof_2 : SiegelModularVarieties.LieValuationPrimesCondition) (dimInProof_5 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3)
    (mulVecLinArithmeticAction : SiegelModularVarieties.SymplecticGroupSubDepCondition) (colLeSpan : SiegelModularVarieties.ContainsSpecialLinearCardCondition) (red : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (s4Impl : SiegelModularVarieties.mvPolynomialInProof_18) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition)
    (a3 : SiegelModularVarieties.CoreConditionToRCondition) (invEqRightInvEIdentityEq : SiegelModularVarieties.ToRCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (coreInProof_11 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach)
    (dyn : Lie.MatrixCartanMatrixCondition) (matrixEqAeval : Lie.MatrixCondition_9) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (coeffIffRange : CoreConditionCondition) (cjImpl : LieValuationPrimesCondition_2)
    (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (s0 : AdelicGaloisAction.DerivationCondition_3) (f3Impl : AdelicGaloisAction.hscalarImpl) (m0 : AdelicGaloisAction.modelInProof_2) (k : AdelicGaloisAction.K) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (pc : AdelicGaloisAction.submoduleInProof_14)
    (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (hk : AdelicGaloisAction.YPairCondition) (psImpl : AdelicGaloisAction.submoduleInProof_10) (sk : AdelicGaloisAction.SubringSpanBoundCondition) (en : Top.MatrixSubmoduleCondition_3) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (sep : SpecialPointFrobenius.PolynomialNatDegreeCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2)
    (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition) (ord : SpecialPointFrobenius.BasisIntermediateFieldCondition S) (natDegreeBound : GaloisRepresentations.PrimeMatrixCondition_6) (ne : SpecialClosureComplexity.MvPolynomialCharZeroCondition) (oneLtValuation : GaloisRepresentations.NumberFieldMvPolynomialCondition_2) (chartAtEqFderiv : E.EqvSymCondition → GaloisRepresentations.SubmoduleFiniteDimensionalCondition) (fullCondition_65 : GaloisRepresentations.NumberFieldMatrixCondition)
    (submoduleBound_3 : GaloisRepresentations.MatrixPrimeCondition) (log : SpecialClosureComplexity.EncArrCondition) (fullCondition_66 : GaloisRepresentations.CenLieCondition) (powMemIdeal : GaloisRepresentations.MatrixIsIntegralCondition) (mk : GaloisRepresentations.SubalgebraPrimeCondition_3) (x : SpecialClosureComplexity.Ext S) (rk : SpecialClosureComplexity.SubalgebraPrimeCondition_2 S) (mvPolynomialSubring : E.subalgebraInProof_25 S) :
    Top.SubmoduleCondition_17 S :=
  evalMemMul a2 l1 l2Impl logLeMul dynInProof dimInProof_3 dynInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan base a1 invEqRightInvEIdentityEq dbImpl coreInProof_11 f1 dyn matrixEqAeval lv addBound_3 dimInProof_2 lieClosure c2 c3Impl coeffIffRange cjImpl primeInProof t1 submoduleInProof_36 s0 f3Impl m0 k addBound_2 canonicalHeights_4 pc univPiFinset oneLtLog en charPIsLocalRing_2
    sep auImpl fin valuationLtOne ord natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 log fullCondition_66 powMemIdeal mk x rk mvPolynomialSubring
    (submoduleInProof_218 a2 l1 l2Impl red s1 s3Impl s4Impl cardGt base a1 a3 dbImpl coreInProof_11 f1 addBound_3 dimInProof_2 univPiFinset (AdelicGaloisAction.arithmeticActionSubring.valuationSubringIffValuation f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 s0 sk psImpl) S)
    (subgroupInProof_3.gen l1 l2Impl base a1 dbImpl coreInProof_11 f1 addBound_3 dimInProof_2 submoduleInProof_36 hk psImpl sk fin S)

end PureShimura.BinaryPolynomialImpl.ForAllDataInProof
