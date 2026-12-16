import P.PureShimuraBounds.AlgebraicPointConditions.AdjoinEqTop
import P.PureShimuraBounds.AlgebraicPointConditions.SumCommTail
import P.PureShimuraBounds.AlgebraicPointConditions.BaseThreePos
import P.PureShimuraBounds.AlgebraicPointConditions.ModelIffSubMembership
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckAckLtAckMaxAddTwo
import P.PureShimuraBounds.AlgebraicPointConditions.SubDepComap
import P.SiegelModularVarieties.NoetherianClosedSets.Update
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.ClosedCondition
import P.PureShimuraBounds.AlgebraicPointConditions.CcOfRealHom
import P.PureShimuraBounds.AlgebraicPointConditions.ExistsAddSubgroup
import P.PureShimuraBounds.AlgebraicPointConditions.MatrixEqExp
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.Small
import P.PureShimuraBounds.AlgebraicPointConditions.Measure
import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd
import P.PureShimuraBounds.AlgebraicPointConditions.EvalEqOne
import P.PureShimuraBounds.AlgebraicPointConditions.IocLeB

set_option autoImplicit false
namespace PureShimuraBounds.U.ForAllDataInProof
open PureShimuraProof PureShimuraBounds.K
variable (o : AllData)
include o

theorem powLeDist_2 : PureShimura.LinearIndependentEvalCondition.padicAlgCl :=
  ⟨submoduleMatrix_29 o, submoduleMatrix_34 o, submoduleMatrixHselfUnfold_2 o, submoduleMatrixHselfUnfold o, subgroupInProof_33 o, binaryPolynomial_2 o, subIff_13 o, subgroupBinaryPolynomial o, submoduleMatrixBinaryPolynomial_2 o,
    submoduleMatrixCoefficientNorm_3 o, allDataHcomapRange o, powerSeriesCoefficientNorm o, canonicalHeights_7 o, lieLieTheor o, lieLieTheor_2 o, lieCanonicalHeights_2 o, lieHcMin_2 o, lieHcMin o,
    lieHcMin_3 o, canonicalHeightsSubgroupZMod_2 o, lieTheor o, subringSubgroupZMod o, submoduleMatrixCanonicalHeights o, mvPolynomialCanonicalHeights o, lieTheorSubring o, findLie o, subgroupZModSubgroup_2 o,
    mvPolynomialInProof_79 o, mvPolynomialInProof_48 o, mvPolynomialInProof_68 o, mvPolynomialInProof_58 o, mvPolynomialInProof_69 o, mvPolynomialInProof_136 o, mvPolynomialInProof_75 o, subgroupZMod_27 o,
    subgroupZModMatrixCondition o, subgroupZMod_14 o⟩
omit o in
theorem colLeSpan : ContainsSpecialLinearCardCondition := IsComplToBilinCondition.colLeSpan K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.algebraicIndependentAlgebraic_2 K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.intermediateFieldInProof_10
theorem mulIdentity_5 : HImageDisjointCondition := fun _ ok =>
  have v := powLeDist_2 o
  have s := modelIffSubMembership v.ch (subringInProof_46 o) v.lv v.boundedDegreePolynomial v.subringInProof_18 (powerSeriesCoefficientNorm_2 o)
  polynomialInProof_3.addGt_17 SiegelOptimalBounds.rangeIdentity_2 (powerSeriesCoefficientNorm_2 o) v.lv v.subringInProof_18 v.psImpl v.isHomogeneousIdentity colLeSpan K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.detIdentity_2 finrankEqSubmodule s (cardOneNeZero (F.ForAllDataInProof.rangeIdentity_2 o) colLeSpan K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.detIdentity_2)
    (CountableToSetAckSuccRightLeAckTheory.lowGen SiegelOptimalBounds.rangeIdentity_2 v.boundedDegreePolynomial v.subringInProof_18 v.al v.t0 v.dimInProof_3 v.dimInProof_5 s idealMvPowerSeries.lowOneApply (low v) idealMvPowerSeries.isAlgClosedAlgebraicClosure_2) ok.grImpl.1 (polynomialInProof_3.powBoundCastInjective (F.ForAllDataInProof.aevalIdentity_2 o) (F.ForAllDataInProof.finrankIdentity o) ok)
theorem ackCondition_3 : ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → EffectiveBound :=
  have v := powLeDist_2 o
  adjoinEqTop_6 SiegelOptimalBounds.rangeIdentity_2 v.lv v.spec colLeSpan K.ForAllDataInProof.intermediateFieldInProof_11 (mulIdentity_5 o) (idealMvPowerSeries.closedCondition_14 v.al v.lv) (baseThreePos v (mvPolynomialInProof_66 o) SiegelOptimalBounds.rangeIdentity_2) 
    (ixImpl (B.factorialBoundMatrix v.lv v.isHomogeneousIdentity (B.OptMemAlgebraicClosureIffTheory.evalEqOne v.n1 (submoduleMatrix_38 o) (submoduleMatrix_40 o) v.kroneckerMapEqTrace v.p2 v.lv v.addBound_3 v.mulVecLinArithmeticAction v.al v.subringInProof_18 v.ixImpl v.ho v.psImpl v.isHomogeneousIdentity v.sp
      v.boundedDegreePolynomial) (B.subringInProof_13.subgroupEquivForallMemImage v.lv v.fr))) idealMvPowerSeries.hJUnfold
theorem detIdentityLeM : ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → GroundNumberFieldCondition :=
  have v := powLeDist_2 o
  G.top v.n1 v.kroneckerMapEqTrace (powerSeriesCoefficientNorm_2 o) v.lv v.mulVecLinArithmeticAction v.subringInProof_18 v.psImpl v.fr v.isHomogeneousIdentity v.ho v.al K.ForAllDataInProof.detIdentity_2 (F.ForAllDataInProof.aevalIdentity_2 o) (F.ForAllDataInProof.finrankIdentity o) PureShimura.ProjectiveEmbedding.MapBindKerTheory.spanIdentity_17
    PureShimura.ProjectiveEmbedding.MapBindKerTheory.existsAddSubgroup G.matrixEqExp

end PureShimuraBounds.U.ForAllDataInProof
