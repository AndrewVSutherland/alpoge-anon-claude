import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DerivIdealSheafIteratePowLe
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.PsiSl
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.UniformPointsMax
import P.SpecialClosureComplexity.AdicRootDecompositions.Mono
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.SubmoduleResidueField
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MulIdentityPos
import P.SpecialClosureComplexity.AdicRootDecompositions.QuotientGroupExtOfMulVecSingle
import P.SpecialClosureComplexity.AdicRootDecompositions.Set
import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleMatrixProjectiveVarieties
import P.SpecialClosureComplexity.AdicRootDecompositions.OnePointReplace2
import P.SpecialClosureComplexity.AdicRootDecompositions.SubtypeEqIdeal
import P.SpecialClosureComplexity.AdicRootDecompositions.TopFinProdFinEquiv
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.KfHkP
import P.SpecialClosureComplexity.AdicRootDecompositions.PullIdentity
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.LogBound2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ToValNormIntCastLeOne
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FractionRingMvPolynomialCarrier
import P.SpecialClosureComplexity.AdicRootDecompositions.ToValRat
import P.SpecialClosureComplexity.AdicRootDecompositions.Small
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.ConstantCoeffEqAdd
import P.SpecialClosureComplexity.AdicRootDecompositions.NilZeroMulVec
import P.SpecialClosureComplexity.AdicRootDecompositions.AevalMvPolynomial
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.HsRange
import P.SpecialClosureComplexity.AdicGaloisRepresentations.NatDegreeNeEval
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IntegralBasisEncardProd
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.ToValMapIsIntegralInt
import P.SpecialClosureComplexity.AdicRootDecompositions.MvPolynomial
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunTraceMatrix
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunTrace
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.CenterInvariant
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.LaMulVecLin
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DomLeBiSup
import P.SpecialClosureComplexity.AdicGaloisRepresentations.Inj
import P.SpecialClosureComplexity.AdicRootDecompositions.VEqZero
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MatrixAevalSubalgebra
import P.SpecialClosureComplexity.AdicRootDecompositions.SubringCondition2
import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleExtEtaleCoordinates2
import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleExt
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Subgroup
import P.SpecialClosureComplexity.AdicRootDecompositions.SubalgebraMatrixXIdentity
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.RelIndexSubgroupOf
import P.SpecialClosureComplexity.AdicRootDecompositions.OutPrime
import P.SpecialClosureComplexity.AdicRootDecompositions.SubringCondition

set_option autoImplicit false
namespace PureShimura.SpecialClosureComplexity.ForAllDataInProof
open AdicIndexBounds
theorem sMemEval (_ : SiegelModularVarieties.F.SubfieldCountableCondition) (_ : AutomorphicForms.BasisAevalIdentityCondition) (_ : F.LieValuationPrimesCondition) (_ : E.DerivationCondition) (_ : AevalIdentitySubmoduleSubmodule) (_ : topInProof_5) (_ : MatrixDepGtCondition) (_ : MemPtsSubMembershipCondition_2) (_ : SubmoduleCompletionBaseCondition) (_ : PolynomialIsIntegralCondition) {S : EvenAevalIdentityValuationData}
    (_ : InvariantKernel.EtaleCoordinatesCondition S) : SubringPullCondition := by
  have := matrixAeval; have := subgroupClosureLe; have := matrixAeval_4; have := subalgebraInProof_115; have := matrixAevalSubalgebra_2; have := subringCondition_10; have := primeOut_7
  have := matrixAeval_7; have := outPrime_14; have := hpHsl; have := hslHsm; have := existsIsTranscendenceBasisSuperset_2; have := aevalMvPolynomial_2
  have := expAevalIdentity.polynomialIdentityLog; have := expAevalIdentity.normBoundInProof_10; have := expAevalIdentity.valuationEqOne_13; have := expAevalIdentity.encardLeEncardEncardImageLe; have := expAevalIdentity.valuationBound_5; have := expAevalIdentity.idealInclusion; have := expAevalIdentity.mvPolynomialInProof_5
  have := NormNatCastEqOneIffPadicTheory.rankOfIsUnitIsUnit; have := NormNatCastEqOneIffPadicTheory.set; have := subfieldInProof_3.mvPolynomialIffHyperfilter; have := subsemiringDep.subsemiringDep_9; have := AbsNatAbsMaxNoIndexClass.hsRange
  have : MatrixLieCondition := by apply submoduleExtEtaleCoordinates <;> with_reducible assumption
  have : AddSubgroupRowCondition := by apply SumMulVecZpowLeZpowRightTheory.subgroupInProof_5 <;> with_reducible assumption
  have : MvPolynomialSubgroupCondition_28 := by apply SumMulVecZpowLeZpowRightTheory.subalgebraMatrixXIdentity <;> with_reducible assumption
  have : MvPolynomialCondition_6 := by apply xIdentityPrimeOut <;> with_reducible assumption
  have : MvPolynomialSubgroupCondition_23 := by apply xIdentity_82 <;> with_reducible assumption
  have : AdicIndexBounds.MvPolynomialSubgroupCondition := by apply powBoundInProof_560 <;> with_reducible assumption
  have : IsAlgClosedDenCondition := by apply SubmoduleMvPolynomialCondition.mvPolynomialEqAdjoin <;> with_reducible assumption
  have : MvPolynomialLinearMapCondition := by apply SubmoduleMvPolynomialCondition.aevalLeEval <;> with_reducible assumption
  have : MvPolynomialTotalDegreeCondition_3 := by apply SubmoduleMvPolynomialCondition.mNePolynomial <;> with_reducible assumption
  have : RangeAlgebraMapCondition := by apply matrixPowerSeries.maxLeRange <;> with_reducible assumption
  have : MatrixSubringCondition_8 := by apply MemISupOfMemInvNegOneTheory.vEqZero_5 <;> with_reducible assumption
  have : LieFullCondition := by apply RootSetMapsToSlTheory.injectiveIdentity <;> with_reducible assumption
  have : SubalgebraFactorialCondition := by apply uniformPointsMax <;> with_reducible assumption
  have : SubmoduleCardCondition_2 := by apply NormNatCastEqOneIffPadicTheory.degreeEqPow <;> with_reducible assumption
  have : SubmoduleLamCondition_2 := by apply NormNatCastEqOneIffPadicTheory.addGtCard <;> with_reducible assumption
  have : SubalgebraSubMembershipCondition := by apply Ab.quotientGroup <;> with_reducible assumption
  have : SubgroupAevalIffCondition := by apply NormNatCastEqOneIffPadicTheory.mulIdentityPos_2 <;> with_reducible assumption
  have : NumberFieldSubringCondition_2 := by apply WeilRestrictionEmbeddings.topInProof_19 <;> with_reducible assumption
  have : CharZeroIsAlgClosedCondition_3 := by apply WeilRestrictionEmbeddings.pullIdentity <;> with_reducible assumption
  have : logBound_19 := by apply ToValInvZpowTheory.logBound_4 <;> with_reducible assumption
  have : SubalgebraFinrankCondition_3 := by apply ProdFilterNotMulProdFilterMemPrimeTheory.swapElim <;> with_reducible assumption
  have : MvPolynomialFactorizationCondition := by apply WeilRestrictionEmbeddings.onePoint_9 <;> with_reducible assumption
  have : InlConditionSubgroupEquivCondition := by apply IndexIInfLeIndexIInfNeZeroTheory.onePointReplace <;> with_reducible assumption
  have : SubringMatrixCondition_8 := by apply genSubgroupEquiv.matrixMembership_15 <;> with_reducible assumption
  have : aevalIdentityEqArithmeticAction := by apply genSubgroupEquiv.mulBoundInProof <;> with_reducible assumption
  have : MatrixEncardCondition := by apply CoeffConstantZeroCondition.constantCoeffEqAdd <;> with_reducible assumption
  have : MonotoneCharZeroCondition := by apply CoeffConstantZeroCondition.aevalEqPolynomial_2 <;> with_reducible assumption
  have : FullCondition_2 := by apply DivisorsSubsetOfDvdCardDivisorsLeTheory.subtypeEqIdeal <;> with_reducible assumption
  apply DivisorsPrimePowOneMemDivisorsTheory.coreSize S <;> with_reducible assumption
end PureShimura.SpecialClosureComplexity.ForAllDataInProof
