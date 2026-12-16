import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.WeightEqSumIsWeightedHomogeneous
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ValuationBound2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ExLeTrans2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.TransitionMap3

set_option autoImplicit false
namespace PureShimura.AevalIdentityDenseConditionCondition
open InvariantKernel FixedLocusForms
theorem factorialBoundAddBound_2 (lv : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (addBound_3 : F.LieSubmoduleCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (mu : SubringSubalgebraCondition_2) (up : CoreConditionArithmeticAction) (normIff : IsAlgClosedMvPolynomialCondition)
    (topIdentity_2 : U.SubmonoidEndIntermediateField_2) (detMatrix : LieCardCondition) (valueEqZero_48 : ContainsSpecialLinearCondition_2) (s1 : FlipConditionCondition_2) (subringEqOne : EvalExpCondition) (rangeLeStar : ModCastBetaReduceTheory.NumberFieldSubmoduleCondition) (existsCastSubmatrix : FixedLocusForms.LocMeasureCondition_3) (fg : SubringCondition_3) (mulNonsingInvCancelLeftDetSmul : SubsemiringDepMatrixCondition_5) (expMemC_2 : SubsemiringDepAevalIffCondition_3)
    (addBoundMvPolynomial : MatrixSubsemiringDepCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (evalIdentity_61 : AddSubgroupSubgroupCondition) (maxNumInProof : AnalyticOnNhdSymCondition) (onePosOneMul_2 : SubmonoidEndMatrixCondition) (polynomialMvPolynomial : AevalIdentityDenseConditionCondition.CardConditionSpanBoundCondition) (inlIdentity_10 : AevalIdentityDenseConditionCondition.IntermediateFieldAevalIffCondition) (dvdOfMulRightDvdDvdOfMulLeftDvdMap : AevalIdentityDenseConditionCondition.DetSubmonoidEndCondition) : AevalIdentityDenseConditionCondition.AddSubgroupLinearIndependent :=
  have factorialBound_4 := ModCastBetaReduceTheory.H.factorialBound_4 cn addBound_2 addBound_3 rangeLeStar detMatrix subringEqOne existsCastSubmatrix
  ModCastBetaReduceTheory.H.evalNeZero_5 (Ab.H.evalIdentityGen mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial cn mu withLpEqStar evalIdentity_61 maxNumInProof onePosOneMul_2 inlIdentity_10 dvdOfMulRightDvdDvdOfMulLeftDvdMap (FiniteDimensionalCardInjAckData.H.cardIdentity lv a2 addBound_3 cn subringInProof_501 mu polynomialMvPolynomial up normIff topIdentity_2 detMatrix valueEqZero_48 s1)
    (ModCastBetaReduceTheory.H.valuationBound_6 l2Impl addBound_3 mu up normIff fg detMatrix subringEqOne factorialBound_4 W.LtPowSelfAddOneLeExpTheory.H.rel)) factorialBound_4
theorem CardCondition.toLexIdentity {κ : Type} {B : ℝ} {x : κ → ℂ} (h : CardCondition B x) : W.CardCondition B x := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).toLexIdentity⟩⟩
theorem CardCondition.coeffGt {κ : Type} {B : ℝ} {x : κ → ℂ} (h : CardCondition B x) {n : ℕ} (l : B ≤ n) :
    x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PureShimuraBounds.IsAlgebraicSubringCondition (PureShimuraBounds.A 1 n) (s * x i) := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => P.coeffGt (a.2 i) l⟩⟩
end PureShimura.AevalIdentityDenseConditionCondition
