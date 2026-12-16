import P.PureShimuraBounds.ZariskiClosureBounds.Lift
import P.PureShimuraBounds.ZariskiClosureBounds.StatementEqProofType
import P.PureShimuraBounds.ZariskiClosureBounds.SignNonposIffRound
import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldValuationSubring
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixGt
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.IterateAddApplyOfRealHom
import P.PureShimuraBounds.ZariskiClosureBounds.FactorialBoundSubring
import P.PureShimuraBounds.ZariskiClosureBounds.EqOrNeMapZero
import P.PureShimuraBounds.ZariskiClosureBounds.OfRealHomAddConj
import P.PureShimuraBounds.ZariskiClosureBounds.WIdentity
import P.PureShimuraBounds.ZariskiClosureBounds.AckLeIterateOfLe

set_option autoImplicit false
namespace PureShimuraBounds.K.ForAllDataInProof
theorem subalgebraGt_6 : primePadicAlgCl_2.subalgebraInProof_9 fun x y : ℝ => x ≤ y := ⟨fun _ => le_antisymm_iff, fun _ _ _ o => mul_le_mul_iff_left₀ (by positivity)⟩
theorem denIsIntegral : IsIntegralFactorialCondition := OptMemAlgebraicClosureIffTheory.denIsIntegral
theorem algebraicIndependentAlgebraic_2 : SubringContainsSpecialLinear_6 := OptMemAlgebraicClosureIffTheory.algebraicIndependentAlgebraic_2
theorem detIdentity_2 : ContainsSpecialLinearNcardCondition := CastNeZeroValInjectiveTheory.factorialBoundSubset denIsIntegral
theorem affineHeightImpl : ContainsSpecialLinearCardCondition_5 := CastNeZeroValInjectiveTheory.eqOrNeMapZero denIsIntegral
theorem intermediateFieldSubalgebraGt_2 : ContainsSpecialLinearCardCondition_4 := CastNeZeroValInjectiveTheory.factorialBoundSubring denIsIntegral
theorem intermediateFieldInProof_11 : SubringAddSubmonoidCondition := primePadicAlgCl_2.intermediateFieldInProof_11
theorem intermediateFieldSubalgebraGt : SubringAddSubmonoidCondition_3 := primePadicAlgCl_2.commuteIdentityImp (T := intermediateFieldInProof_9) (fun _ => subalgebraGt_6) fun _ _ => unpairPair.sMemEval
theorem intermediateFieldValuationSubring : SubringAddSubmonoidCondition_2 := subringInProof_34.intermediateFieldValuationSubring
theorem mNePolynomial (K : Type) [Field K] : MvPolynomialTotalDegreeCondition_3 K := P.mNePolynomial K
theorem mvPolynomialEqT : CardAlgOfSizeCondition := P.mvPolynomialEqT
theorem intermediateFieldInProof_10 : ContainsSpecialLinearElimCard := primePadicAlgCl_2.intermediateFieldInProof_10
theorem intermediateFieldSubalgebraGt_3 : ContainsSpecialLinearElimCard_4 := primePadicAlgCl_2.replaceAckMembership (T := intermediateFieldInProof_9) (fun _ => subalgebraGt_6) (fun _ _ => unpairPair.sMemEval) fun _ => primePadicAlgCl_2.oneGt_2
theorem mvPolynomialEqLam : ContainsSpecialLinearElimCard_2 := unpairPair.mvPolynomialEqLam
theorem idealMembership_2 : CharZeroIsAlgClosedCondition_5 := SingleSubAddCancelCondition.idealMembership_2 intermediateFieldSubalgebraGt intermediateFieldSubalgebraGt_3 algebraicIndependentAlgebraic_2 denIsIntegral
theorem valuationEqOne_9 : Vleft := hMap_23.valuationEqOne_9 denIsIntegral
theorem matrixGt_12 : Vright := hMap_23.matrixGt_12 denIsIntegral
theorem matrixEqSpan : SubmoduleContainsSpecialLinear_2 := P.matrixEqSpan intermediateFieldInProof_10 algebraicIndependentAlgebraic_2
theorem wIdentity_2 : MatrixMvPolynomialCondition_9 := expSym_6.wIdentity_2
theorem norm : SubgroupFiniteIndexCondition := matrixInProof_2.norm
end PureShimuraBounds.K.ForAllDataInProof
