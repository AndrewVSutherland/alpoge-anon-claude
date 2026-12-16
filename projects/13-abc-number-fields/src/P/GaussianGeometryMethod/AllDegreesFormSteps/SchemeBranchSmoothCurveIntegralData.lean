import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition2
import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

theorem depFinrankBound (depCondition_8 : DepCondition_3) (ref : DepStdCondition_4) (good : DepStdCondition)
    (weierstrassPIdentity : DepPrimesCondition_4) (top : DepPrimesCondition_3)
    (mvPolynomialInProof_4 : DepPrimesCondition_7) (small : DepPrimesCondition_9) (mvPolynomialEqLam : DepPrimesCondition_6) (mvPolynomialDvdAeval : DepPrimesCondition_8)
    (atTopAlgebraMap : DepPrimesCondition_10) :
    DepStdCondition_3 := by
  intro A n ι _ _ K dep τ hK sh finrankBound_7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK.num sh R finrankBound_7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCondition_8 K dep τ hK.num sh
  refine ⟨⟨q, R.mvPolynomialEqAeval q m, R.F, logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ, fun l => m * rangeInclusion K τ l, mv, hq.le,
    ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ 0).2.1, R.depFilter, fun α => ⟨(r.kind.2 α ▸ (r.size (algebraMapIdentity K dep τ α)).1 :),
        (r.size _).2⟩, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPIdentity K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        mvPolynomialInProof_4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ =>
        ⟨R.subInProof_19 q m ω, ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ 0).2.1,
    mvPolynomialEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPolynomialDvdAeval K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure SchemeBranchSmoothCurveIntegralData : Prop where
  finishInProof : HeightTransferCondition_16
  arithmeticAllDegreesForm_7 : HeightTransferCondition_22
  transfer : HeightTransferCondition
  finishInProof_9 : HeightTransferCondition_23
  finishInProof_4 : HeightTransferCondition_8
  finishInProof_3 : HeightTransferCondition_11
  finishInProof_6 : HeightTransferCondition_14
  finishInProof_10 : HeightTransferCondition_15
  finishInProof_12 : HeightTransferCondition_26
  finishInProof_15 : HeightTransferCondition_9
  finishInProof_8 : HeightTransferCondition_12
  finishInProof_11 : HeightTransferCondition_13
  finishInProof_2 : HeightTransferCondition_10
  finishInProof_17 : HeightTransferCondition_19
  heightTransferHlocMon : HeightTransferCondition_27
  finishInProof_7 : HeightTransferCondition_20
  midpoint : HeightTransferCondition_18
  finishInProof_5 : HeightTransferCondition_17
  finishInProof_13 : TypConditionCardConditionCondition_2
  finishInProof_14 : HeightTransferDepConditionCondition_5
  finishInProof_16 : ArithmeticAllDegreesFormCondition_35

theorem transferHeightTransfer (arith : ∃ A : ArithmeticGaussianGeometry, PrimesMatrixCondition A) (extend : NumberFieldCondition_14)
    (bGt : ModelConditionCondition_3) (finishInProof_18 : NumberFieldPrimesCondition)
    (finrankFinrankPos_4 : NumberFieldCondition_13) (finishInProof_19 : NumberFieldIndicatorIdentity)
    (level : MaxLogCondition_4) (evalEqPow : SchemeBranchSmoothCurveIntegralData)
    (st : BirationalData) : NumberFieldOrderReductionCondition := by
  have finishInProof : NumberFieldCondition_3 := evalEqPow.finishInProof finishInProof_18
  have arithmeticAllDegreesForm_7 : NumberFieldExpCondition_2 := evalEqPow.arithmeticAllDegreesForm_7
  have transfer : HeightTransferImpl := evalEqPow.transfer finishInProof
  have finishInProof_9 : ArithmeticAllDegreesFormCondition_12 := evalEqPow.finishInProof_9
  have finishInProof_4 : TypCondition_2 := evalEqPow.finishInProof_4
  have finishInProof_3 : SubmoduleDecCondition := evalEqPow.finishInProof_3
  have finishInProof_6 : SubmoduleFamCondition := evalEqPow.finishInProof_6
  have finishInProof_10 : SubmoduleElimCondition := evalEqPow.finishInProof_10
  have finishInProof_12 : SubmoduleFamCondition_2 := evalEqPow.finishInProof_12 finishInProof transfer finishInProof_4
  have finishInProof_15 : SubmoduleCardCondition_7 := evalEqPow.finishInProof_15 finishInProof transfer finishInProof_4 finishInProof_3
  have finishInProof_8 : PminInjectiveCondition := evalEqPow.finishInProof_8 finishInProof arithmeticAllDegreesForm_7
  have finishInProof_11 : SubmoduleTopCondition := evalEqPow.finishInProof_11 finishInProof finishInProof_4 finishInProof_8
  have finishInProof_2 : SubmoduleLocCondition_2 := evalEqPow.finishInProof_2 finishInProof transfer finishInProof_4
  have finishInProof_17 : SubmoduleLocCondition_4 := evalEqPow.finishInProof_17
  have heightTransferHlocMon : SubgroupEquivCardCondition := evalEqPow.heightTransferHlocMon finishInProof transfer finishInProof_17
  have finishInProof_7 : SubgroupEquivCondition := evalEqPow.finishInProof_7 transfer heightTransferHlocMon
  have midpoint : PlaceMatrixCondition := evalEqPow.midpoint
  have finishInProof_5 : SubmoduleCondition_15 := evalEqPow.finishInProof_5 finishInProof_4 finishInProof_3
  have finishInProof_13 : MetricSpaceDistCondition := evalEqPow.finishInProof_13
  have finishInProof_14 : CardMembershipCardCondition := evalEqPow.finishInProof_14
  have finishInProof_16 : PrimesResCondition := evalEqPow.finishInProof_16 finishInProof_18
  have finish : SubmoduleSubgroupEquivCondition := st.finish finishInProof finishInProof_9 finishInProof_4 finishInProof_3
  have liouvilleInProof_54 : BaseLiftCondition := st.liouvilleInProof_54 finishInProof finishInProof_4 finishInProof_3 finishInProof_6 finish
  have liouvilleInProof_50 : BoundedDegreeCondition := st.liouvilleInProof_50 finishInProof transfer finishInProof_6 finishInProof_5 finish
  have liouvilleInProof_65 : ElimLogCondition := st.liouvilleInProof_65 finishInProof arithmeticAllDegreesForm_7 finishInProof_4 finishInProof_3 finishInProof_6 finishInProof_8
      finishInProof_13 finish
  have liouvilleInProof_70 : CardCondition_9 := st.liouvilleInProof_70 finishInProof finishInProof_9 finishInProof_4 finishInProof_3 finishInProof_6
      finishInProof_15 finish
  have liouvilleInProof_47 : ElimLogCondition_2 := st.liouvilleInProof_47 finishInProof finishInProof_3 finishInProof_6 finishInProof_10 finish
  have liouvilleInProof_53 : NumberFieldCondition_7 := st.liouvilleInProof_53 finrankFinrankPos_4
  have codeEquivFin : RankInjOnCondition := st.codeEquivFin
  have liouvilleInProof_68 : MatrixMatrixConditionCondition := st.liouvilleInProof_68 codeEquivFin
  have swapAt : SubmoduleIsUnitCondition := st.swapAt finishInProof_4 codeEquivFin
  have liouvilleInProof_58 : TopBotCondition_4 := st.liouvilleInProof_58 finishInProof_4 codeEquivFin
  have hflatCharZero : TopBotCondition_3 := st.hflatCharZero finishInProof_6
  have liouvilleInProof_66 : SubmoduleTopCondition_3 := st.liouvilleInProof_66 finishInProof finishInProof_11 codeEquivFin
  have liouvilleInProof_69 : SubmoduleTopCondition_2 := st.liouvilleInProof_69 finishInProof arithmeticAllDegreesForm_7 finishInProof_3 finishInProof_6 finishInProof_12 finishInProof_9
      swapAt liouvilleInProof_66
  have liouvilleInProof_31 : PrimesSubgroupEquivCondition_2 := st.liouvilleInProof_31
  have hMap_30 : TopBotCondition_2 := st.hMap_30 finishInProof arithmeticAllDegreesForm_7 finishInProof_4 finishInProof_3 finishInProof_6
      finishInProof_12
    finishInProof_9 finishInProof_13 finish codeEquivFin liouvilleInProof_58 liouvilleInProof_66 liouvilleInProof_69 liouvilleInProof_31
  have liouvilleInProof_64 : BoundedDegreeCondition_5 := st.liouvilleInProof_64 finishInProof arithmeticAllDegreesForm_7 finishInProof_3 finishInProof_6 finishInProof_12
      finishInProof_9 finish
    codeEquivFin swapAt liouvilleInProof_66 liouvilleInProof_69 liouvilleInProof_31
  have liouvilleInProof_51 : MatrixConditionCondition_2 := st.liouvilleInProof_51 finishInProof finishInProof_3 finishInProof_6 finish liouvilleInProof_54 liouvilleInProof_50
      codeEquivFin liouvilleInProof_68
  have liouvilleInProof_55 : BaseCardCondition := st.liouvilleInProof_55 arithmeticAllDegreesForm_7 liouvilleInProof_54 liouvilleInProof_70 codeEquivFin hflatCharZero
      liouvilleInProof_64 liouvilleInProof_51
  have liouvilleInProof_61 : LiftSingleCondition := st.liouvilleInProof_61 liouvilleInProof_54 liouvilleInProof_50 liouvilleInProof_65 liouvilleInProof_70 liouvilleInProof_47
  have liouvilleInProof_46 : CardMembershipBaseCondition := st.liouvilleInProof_46 liouvilleInProof_54 liouvilleInProof_61
  have liouvilleInProof_62 : CardSubmoduleIdentityCondition := st.liouvilleInProof_62 liouvilleInProof_54 codeEquivFin hflatCharZero hMap_30 liouvilleInProof_51
  have liouvilleInProof_60 : SubmoduleIdentityPhaseCondition := st.liouvilleInProof_60 liouvilleInProof_62 liouvilleInProof_55 liouvilleInProof_51
  have liouvilleInProof_56 : CardCondition_17 := st.liouvilleInProof_56 arithmeticAllDegreesForm_7 codeEquivFin hflatCharZero liouvilleInProof_64 liouvilleInProof_55
      liouvilleInProof_60
    liouvilleInProof_51
  have arithmeticCondition : ArithmeticCondition_8 := st.arithmeticCondition transfer
  have liouvilleInProof_2 : ArithmeticCondition_7 := st.liouvilleInProof_2 finishInProof transfer finishInProof_4 finishInProof_3 finishInProof_2 arithmeticCondition
  have liouvilleInProof_6 : DepMatrixDepCondition := st.liouvilleInProof_6
  have liouvilleInProof_26 : SubmoduleLocCondition := st.liouvilleInProof_26 finishInProof finishInProof_4 liouvilleInProof_2 liouvilleInProof_6
  have liouvilleInProof_9 : DepCondition_10 := st.liouvilleInProof_9 liouvilleInProof_2 liouvilleInProof_6
  have liouvilleInProof_5 : SubmoduleCardCondition_5 := st.liouvilleInProof_5 finishInProof_6
  have liouvilleInProof_3 : FamDistCondition := st.liouvilleInProof_3 finishInProof finishInProof_9 finishInProof_3 finishInProof_12 arithmeticCondition
  have liouvilleInProof_13 : PrimesLocCondition := st.liouvilleInProof_13
  have liouvilleInProof_45 : StdSubmoduleCondition := st.liouvilleInProof_45 finishInProof finishInProof_4 finishInProof_3 finishInProof_15 liouvilleInProof_6
  have liouvilleInProof_29 : SubmoduleSubgroupEquivCondition_3 := st.liouvilleInProof_29 finishInProof arithmeticAllDegreesForm_7 finishInProof_3 finishInProof_11
  have liouvilleInProof_17 : StdLogCondition := st.liouvilleInProof_17 finishInProof arithmeticAllDegreesForm_7 liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3 liouvilleInProof_29
  have liouvilleInProof_67 : SubmoduleSubgroupEquivCondition_2 := st.liouvilleInProof_67 finishInProof transfer finishInProof_3 finishInProof_5 arithmeticCondition
  have existsMatrixDiagonal : SubmoduleCardCondition := st.existsMatrixDiagonal arithmeticCondition liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3 liouvilleInProof_67
  have upperBound : PrimesSubCondition_2 := st.upperBound
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCondition := st.linearIndependentFintypeCardLe
  have liouvilleInProof : DepCondition_3 := st.liouvilleInProof
  have liouvilleInProof_38 : DepCondition_4 := st.liouvilleInProof_38 liouvilleInProof
  have liouvilleInProof_4 : DepCondition_5 := st.liouvilleInProof_4 finishInProof_9 liouvilleInProof
  have liouvilleInProof_12 : DepCondition_8 := st.liouvilleInProof_12 finishInProof_9 liouvilleInProof liouvilleInProof_4
  have liouvilleInProof_41 : DepStdCondition_4 := st.liouvilleInProof_41 liouvilleInProof liouvilleInProof_45 liouvilleInProof_26 existsMatrixDiagonal
  have pointRep : DepStdCondition := st.pointRep finishInProof transfer liouvilleInProof arithmeticCondition liouvilleInProof_17
  have liouvilleInProof_14 : DepPrimesCondition := st.liouvilleInProof_14 liouvilleInProof liouvilleInProof_13
  have liouvilleInProof_15 : DepPrimesCondition_4 := st.liouvilleInProof_15 liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3
      liouvilleInProof_13 liouvilleInProof_14
  have liouvilleInProof_11 : DepPrimesCondition_2 := st.liouvilleInProof_11 finishInProof liouvilleInProof liouvilleInProof_38 liouvilleInProof_5
  have denDom : ExplicitInequalitiesCondition := st.denDom midpoint liouvilleInProof_4
  have liouvilleInProof_16 : DepPrimesCondition_5 := st.liouvilleInProof_16 liouvilleInProof_15 denDom
  have liouvilleInProof_40 : DepPrimesCondition_3 := st.liouvilleInProof_40 finishInProof_2 finishInProof_7 arithmeticCondition liouvilleInProof_15 liouvilleInProof_11
      liouvilleInProof_16
  have liouvilleInProof_42 : DepPrimesCondition_7 := st.liouvilleInProof_42 liouvilleInProof liouvilleInProof_4 liouvilleInProof_12 liouvilleInProof_26 liouvilleInProof_5 liouvilleInProof_3
  have liouvilleInProof_36 : DepPrimesCondition_9 := st.liouvilleInProof_36 liouvilleInProof liouvilleInProof_38 liouvilleInProof_5 liouvilleInProof_15
  have liouvilleInProof_34 : DepPrimesCondition_6 := st.liouvilleInProof_34 liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3
  have liouvilleInProof_39 : DepPrimesCondition_8 := st.liouvilleInProof_39 liouvilleInProof liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3
  have liouvilleInProof_37 : DepPrimesCondition_10 := st.liouvilleInProof_37 liouvilleInProof liouvilleInProof_38 liouvilleInProof_5
  have liouvilleInProof_32 : DepSpecialisesElimCondition := st.liouvilleInProof_32 finishInProof_4 liouvilleInProof_6
  have liouvilleInProof_19 : DepMatrixCondition_3 := st.liouvilleInProof_19 finishInProof_2 liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2
      liouvilleInProof_5 liouvilleInProof_3
  have liouvilleInProof_33 : DepMatrixCondition_4 := st.liouvilleInProof_33 finishInProof_2 arithmeticCondition liouvilleInProof_2
  have liouvilleInProof_22 : DepStdCondition_5 := st.liouvilleInProof_22 liouvilleInProof liouvilleInProof_4 liouvilleInProof_45 liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3 arithmeticCondition
      liouvilleInProof_33
  have liouvilleInProof_20 : DepCondition_7 := st.liouvilleInProof_20 finishInProof finishInProof_4 finishInProof_3 arithmeticCondition
  have liouvilleInProof_35 : DepSubCondition_2 := st.liouvilleInProof_35 finishInProof
  have liouvilleInProof_8 : DepSubCondition := st.liouvilleInProof_8 finishInProof liouvilleInProof liouvilleInProof_5 liouvilleInProof_35
  have liouvilleInProof_7 : DepSubgroupEquivCondition := st.liouvilleInProof_7 liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_9 liouvilleInProof_20 liouvilleInProof_35
  have liouvilleInProof_10 : DepForAllDataCondition := st.liouvilleInProof_10 finishInProof liouvilleInProof_32 liouvilleInProof_8 liouvilleInProof_7
  have liouvilleInProof_21 : DepIntegralIdentityCondition := st.liouvilleInProof_21 finishInProof_2 arithmeticCondition liouvilleInProof_2 liouvilleInProof_10 upperBound
  have corner : DepDistCondition := st.corner finishInProof_9 liouvilleInProof liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3
  have liouvilleInProof_23 : DepCondition_9 := st.liouvilleInProof_23 finishInProof_2 arithmeticCondition liouvilleInProof_6 liouvilleInProof_10
  have liouvilleInProof_27 : DepDepConditionCondition := st.liouvilleInProof_27 liouvilleInProof_6 liouvilleInProof_8 liouvilleInProof_7
  have congruence : ToBlocksCondition := st.congruence arithmeticAllDegreesForm_7 arithmeticCondition liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_9 liouvilleInProof_29
      liouvilleInProof_19
    liouvilleInProof_20 liouvilleInProof_8 liouvilleInProof_7
  have liouville : Liouville := st.liouville liouvilleInProof liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_9 liouvilleInProof_5 liouvilleInProof_3
      linearIndependentFintypeCardLe
    liouvilleInProof_10 liouvilleInProof_21 corner
  have reduction : NumberFieldFinrankCondition := st.reduction finishInProof arithmeticAllDegreesForm_7 liouvilleInProof liouvilleInProof_5 liouvilleInProof_8
      liouvilleInProof_7
  have liouvilleInProof_28 : OrderReductionHypothesesDepCondition := st.liouvilleInProof_28
  have othersInProof : DepStdCondition_2 := st.othersInProof
  have liouvilleInProof_24 : DepOrderReductionHypothesesCondition := st.liouvilleInProof_24 arithmeticAllDegreesForm_7 liouvilleInProof_28
  have liouvilleInProof_25 : DepMatrixCondition_2 := st.liouvilleInProof_25 liouvilleInProof_6
  have hPointRepIdentity : DepStdCondition_3 := depFinrankBound liouvilleInProof liouvilleInProof_41 pointRep liouvilleInProof_15
      liouvilleInProof_40 liouvilleInProof_42
    liouvilleInProof_36 liouvilleInProof_34 liouvilleInProof_39 liouvilleInProof_37
  have liouvilleInProof_43 : StdOrderReductionHypothesesCondition := st.liouvilleInProof_43 liouvilleInProof_28 othersInProof liouvilleInProof_25 hPointRepIdentity
      liouvilleInProof_22
    liouvilleInProof_23 liouvilleInProof_27 congruence liouville reduction liouvilleInProof_24
  have liouvilleInProof_52 : NumberFieldLogFinrankCondition_2 := st.liouvilleInProof_52
  have liouvilleInProof_18 : ContainsSpecialLinearCardCondition_10 := st.liouvilleInProof_18 finishInProof_14
  have liouvilleInProof_30 : LamExpCondition := st.liouvilleInProof_30
  have liouvilleInProof_57 : SubmoduleCondition_19 := st.liouvilleInProof_57 liouvilleInProof_30
  have liouvilleInProof_63 : SubmoduleInsertRangeCondition := st.liouvilleInProof_63 finishInProof_18 liouvilleInProof_18 liouvilleInProof_30
  have liouvilleInProof_49 : SubmoduleCondition_21 := st.liouvilleInProof_49 liouvilleInProof_30 liouvilleInProof_57 liouvilleInProof_63 liouvilleInProof_46
  have liouvilleInProof_48 : LogFinrankSubmoduleCondition := st.liouvilleInProof_48 arithmeticAllDegreesForm_7 liouvilleInProof_30
  have liouvilleInProof_59 : LogFinrankSubmoduleCondition_2 := st.liouvilleInProof_59 finishInProof arithmeticAllDegreesForm_7 finishInProof_3 liouvilleInProof_54 liouvilleInProof_56 liouvilleInProof_30
      liouvilleInProof_57
    liouvilleInProof_63 liouvilleInProof_49
  intro F _ _ T s m J hyp one hJImpl
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempty_arakelovDegree A₀
  obtain ⟨B, dg, elimInProof_3⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.RuleSystemTransfer.powBoundInProof_74 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := liouvilleInProof_52 F T.n m J n0 nm hJImpl
  obtain ⟨G⟩ := finishInProof_19 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := liouvilleInProof_53 F
  obtain ⟨s₁, s₂⟩ := liouvilleInProof_18 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, factorialBound, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : SubmoduleMaskElimMaskData := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, pMemIdeal⟩ := finishInProof_16 (A := A) S₀ ξ (bGt A) (S₀.hValueNonneg_3.trans num.zilberPinkHeightsIdentity.2.1) cont
  have pre : submoduleInProof_22 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, factorialBound, pMemIdeal, sizes, elimInProof_3⟩
  exact liouvilleInProof_43 (A := A) T (insertRangeSubmodule S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨liouvilleInProof_48 pre, (liouvilleInProof_59 pre).1, (liouvilleInProof_59 pre).2⟩ hyp one rfl tol

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
