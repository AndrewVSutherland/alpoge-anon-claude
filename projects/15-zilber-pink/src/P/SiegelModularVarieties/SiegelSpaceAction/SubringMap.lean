import P.MixedShimuraVarieties.MixedShimuraData.MonoDepGt
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticAction
import P.SiegelModularVarieties.SiegelSpaceAction.DenSym
import P.SiegelModularVarieties.SiegelSpaceAction.PolynomialDerivative
import P.SiegelModularVarieties.SiegelSpaceAction.MvPolynomialEval
import P.SiegelModularVarieties.SiegelSpaceAction.ElimFiniteSubcoverMemI
import P.SiegelModularVarieties.SiegelSpaceAction.HsurjHball
import P.SiegelModularVarieties.SiegelSpaceAction.MulIdentityOfReal
import P.SiegelModularVarieties.SiegelSpaceAction.SymOfApply
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticActionSym
import P.SiegelModularVarieties.SiegelSpaceAction.SymPosDef
import P.SiegelModularVarieties.UniformizingMaps.LowSubmodule
import P.SiegelModularVarieties.UniformizingMaps.DecayFactorial
import P.SiegelModularVarieties.UniformizingMaps.ValuationBound

set_option autoImplicit false
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
theorem subringInProof_19 (a : SubmoduleFrameSubalgebraEmbGraphData) : subringInProof_16 :=
  have j2Impl := arithmeticActionSym hfInProof
  have k3 := lowSubmodule mulIdentityOfReal symOfApply (symPosDef hfInProof mulIdentityOfReal symOfApply) huPairIdentity
  have coreInProof_58 := polynomialDerivative_2 analyticAtAnalyticAt hleftInProof
  have coreInProof_20 := elimFiniteSubcoverMemI coreInProof_58 mvPolynomialEval_7
  have canonicalHeights_11 := submoduleInProof_31.memSym a.l.extInProof_8 k3
  ⟨j2Impl, huPairIdentity, k3, pairIdentityValuationBound a.G.f.coeffX a.l.extInProof_10 a.l.extInProof_8 a.l.extInProof_9 a.l.extInProof_3 j2Impl a.b.extInProof_2 a.b.extInProof_5 OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst elimMvPolynomial_2 a.valuationBound, canonicalHeights_11,
    valuationBoundCanonicalHeights a.b.hB1 OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst a.valuationBound (submoduleInProof_31.decayFactorial a.G.f.submoduleMatrix_17 symOfApply j2Impl) canonicalHeights_11 (OptimalSubvarieties.UniformizingMaps.P.isAlgebraicInProof_11 elimCondition_2 fractionRingMvPolynomial hleftInProof
      (denSym j2Impl coreInProof_58 coreInProof_20) hcoordEach_4 SiegelModularVarieties.SequenceOfBlowupsCondition.R.isDomainMvPolynomial (hsurjHball isPathConnectedIsConnected coreInProof_20) OptimalSubvarieties.UniformizingMaps.P.pNeNatDegree (OptimalSubvarieties.UniformizingMaps.P.valuationBoundImage_2 j2Impl isPathConnectedIsConnected
        (OptimalSubvarieties.UniformizingMaps.P.isOpenIsOpenLt j2Impl (SiegelModularVarieties.SequenceOfBlowupsCondition.H.haveIConvex j2Impl (SiegelModularVarieties.SequenceOfBlowupsCondition.H.memBallSelfSwap j2Impl))) (OptimalSubvarieties.UniformizingMaps.P.totalDegreeEqAeval isPathConnectedIsConnected)))⟩
theorem existsAddSubgroup (a : SubmoduleFrameSubalgebraEmbGraphData) : AddSubgroupMatrixCondition_2 := PureShimura.MonodromyFramework.P.existsAddSubgroup a.G.f.conjInProof_12
theorem subringMapInProof_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) : SubMembershipIsFormCondition → BaseVarSubMembershipCondition → IsCompactSubgroupCondition → ModelSubmoduleSubmoduleCondition → InfinitePlaceModelCondition → MatrixOptCondition → IsAlgClosedDenCondition → SubfieldCountableCondition → ClosedFormsCondition → IsAlgClosedMvPolynomialCondition_2 → CharZeroIntermediateFieldCondition_7 → ComapIdentityOfRealCondition → InfinitePlaceClosedCondition := monoDepGt_8 a y (subringInProof_19 a)
end MixedShimura.ModelSequenceOfBlowupsCondition
