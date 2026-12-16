import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog
import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.ResidueGeometry.PrimeErrorTerms.FilterPrimesIdentity

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem depFinrankBound (depCondition_8 : DepCondition_3) (ref : DepStdCondition_4) (good : DepStdCondition) (weierstrassPIdentity : DepPrimesCondition_4) (top : DepPrimesCondition_3)
    (mvPolynomialInProof_4 : DepPrimesCondition_7) (small : DepPrimesCondition_9) (mvPolynomialEqLam : DepPrimesCondition_6) (mvPolynomialDvdAeval : DepPrimesCondition_8) (atTopAlgebraMap : DepPrimesCondition_10) :
    DepStdCondition_3 := by
  intro A d n ι _ _ K dep τ hK sh finrankBound_7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK sh R finrankBound_7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCondition_8 K dep τ hK.num sh
  have completionIdentity : ∀ β, (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) (β, true) + K.realInProof_2 ≤ (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) (β, false) := fun β => by
    have e := r.hDepEqAdd β _ (r.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
    have hJImpl : 0 ≤ K.J := le_trans (by positivity) hK.num.powBoundInProof_9
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * K.L := by unfold RealDepData.L; positivity
    change K.realInProof_2 + K.realInProof_2 ≤ logHeightLeFinrank_2 K dep (zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)))
    linarith [hK.num.logDetEqMax.2.2.2.1]
  refine ⟨⟨q, R.mvPolynomialEqAeval q m, R.F, logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ, fun l => m * rangeInclusion K τ l, mv, hq.mem,
    ((A.pl q).integralIdentityIdentity _ 0).2.1, R.depFilter, fun α => r.size _, completionIdentity, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPIdentity K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, mvPolynomialInProof_4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ => ⟨R.subInProof_19 q m ω, ((A.pl q).integralIdentityIdentity _ 0).2.1,
    mvPolynomialEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPolynomialDvdAeval K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem varArithmetic_2 (varArithmetic : VarRepInlConditionLiouvilleData) (st : BirationalData) {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData} {S : PrimesPminLogPminData d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} (pre : submoduleInProof_22 S b C J t (100 * m ^ 3)) (hyp : AtomRulesTheory.OrderReductionHypotheses T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : AtomRulesTheory.ArithmeticPrimeCondition T s m Q' J := by
  have liouvilleInProof_30 : LamExpCondition := st.liouvilleInProof_30 varArithmetic
  have liouvilleInProof_74 : SubmoduleCondition_52 := st.liouvilleInProof_74 varArithmetic liouvilleInProof_30
  have liouvilleInProof_77 : SubmoduleCondition_58 := st.liouvilleInProof_77 varArithmetic liouvilleInProof_30 liouvilleInProof_74
  have liouvilleInProof_78 : SubmoduleCondition_57 := st.liouvilleInProof_78 varArithmetic liouvilleInProof_30 liouvilleInProof_74
  have liouvilleInProof_76 : SubmoduleCondition_59 := st.liouvilleInProof_76 varArithmetic liouvilleInProof_30 liouvilleInProof_74
  have arithmeticCondition : ArithmeticCondition_8 := st.arithmeticCondition varArithmetic
  have liouvilleInProof_2 : ArithmeticCondition_7 := st.liouvilleInProof_2 varArithmetic arithmeticCondition
  have liouvilleInProof_44 : SubgroupEquivCardCondition_2 := st.liouvilleInProof_44 varArithmetic
  have liouvilleInProof_3 : FamDistCondition := st.liouvilleInProof_3 varArithmetic arithmeticCondition
  have liouvilleInProof_75 : TopBotCondition_5 := st.liouvilleInProof_75 varArithmetic
  have liouvilleInProof_73 : TopBotCondition_6 := st.liouvilleInProof_73 varArithmetic
  have liouvilleInProof_9 : DepCondition_10 := st.liouvilleInProof_9 varArithmetic liouvilleInProof_73
  have liouvilleInProof_13 : PrimesLocCondition := st.liouvilleInProof_13 varArithmetic
  have liouvilleInProof_17 : StdLogCondition := st.liouvilleInProof_17 varArithmetic liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have upperBound : PrimesSubCondition_2 := st.upperBound varArithmetic
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCondition := st.linearIndependentFintypeCardLe varArithmetic
  have liouvilleInProof : DepCondition_3 := st.liouvilleInProof varArithmetic
  have liouvilleInProof_38 : DepCondition_4 := st.liouvilleInProof_38 varArithmetic liouvilleInProof
  have liouvilleInProof_4 : DepCondition_5 := st.liouvilleInProof_4 varArithmetic liouvilleInProof
  have liouvilleInProof_12 : DepCondition_8 := st.liouvilleInProof_12 varArithmetic liouvilleInProof liouvilleInProof_4
  have liouvilleInProof_41 : DepStdCondition_4 := st.liouvilleInProof_41 varArithmetic liouvilleInProof liouvilleInProof_2
  have pointRep : DepStdCondition := st.pointRep varArithmetic liouvilleInProof arithmeticCondition liouvilleInProof_17
  have liouvilleInProof_14 : DepPrimesCondition := st.liouvilleInProof_14 varArithmetic liouvilleInProof liouvilleInProof_13
  have liouvilleInProof_15 : DepPrimesCondition_4 := st.liouvilleInProof_15 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_13 liouvilleInProof_14
  have liouvilleInProof_11 : DepPrimesCondition_2 := st.liouvilleInProof_11 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_44
  have liouvilleInProof_16 : DepPrimesCondition_5 := st.liouvilleInProof_16 varArithmetic liouvilleInProof_15
  have liouvilleInProof_40 : DepPrimesCondition_3 := st.liouvilleInProof_40 varArithmetic arithmeticCondition liouvilleInProof_15 liouvilleInProof_11 liouvilleInProof_16
  have liouvilleInProof_42 : DepPrimesCondition_7 := st.liouvilleInProof_42 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_12 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_36 : DepPrimesCondition_9 := st.liouvilleInProof_36 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_75 liouvilleInProof_15
  have liouvilleInProof_34 : DepPrimesCondition_6 := st.liouvilleInProof_34 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_39 : DepPrimesCondition_8 := st.liouvilleInProof_39 varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_73
  have liouvilleInProof_37 : DepPrimesCondition_10 := st.liouvilleInProof_37 varArithmetic liouvilleInProof liouvilleInProof_38 liouvilleInProof_75
  have liouvilleInProof_72 : DepMatrixCondition_6 := st.liouvilleInProof_72 varArithmetic
  have liouvilleInProof_25 : DepMatrixCondition_2 := st.liouvilleInProof_25 varArithmetic
  have liouvilleInProof_32 : DepSpecialisesElimCondition := st.liouvilleInProof_32 varArithmetic liouvilleInProof_25
  have liouvilleInProof_19 : DepMatrixCondition_3 := st.liouvilleInProof_19 varArithmetic liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_33 : DepMatrixCondition_4 := st.liouvilleInProof_33 varArithmetic arithmeticCondition liouvilleInProof_2
  have liouvilleInProof_22 : DepStdCondition_5 := st.liouvilleInProof_22 varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 arithmeticCondition liouvilleInProof_33
  have liouvilleInProof_20 : DepCondition_7 := st.liouvilleInProof_20 varArithmetic liouvilleInProof_4 arithmeticCondition liouvilleInProof_25
  have liouvilleInProof_35 : DepSubCondition_2 := st.liouvilleInProof_35 varArithmetic
  have liouvilleInProof_8 : DepSubCondition := st.liouvilleInProof_8 varArithmetic liouvilleInProof liouvilleInProof_44 liouvilleInProof_35
  have liouvilleInProof_7 : DepSubgroupEquivCondition := st.liouvilleInProof_7 varArithmetic liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_20 liouvilleInProof_35
  have liouvilleInProof_10 : DepForAllDataCondition := st.liouvilleInProof_10 varArithmetic liouvilleInProof_32 liouvilleInProof_8 liouvilleInProof_7
  have liouvilleInProof_21 : DepIntegralIdentityCondition := st.liouvilleInProof_21 varArithmetic arithmeticCondition liouvilleInProof_2 liouvilleInProof_10 upperBound
  have corner : DepDistCondition := st.corner varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3
  have liouvilleInProof_23 : DepCondition_9 := st.liouvilleInProof_23 varArithmetic arithmeticCondition liouvilleInProof_72 liouvilleInProof_10
  have liouvilleInProof_27 : DepDepConditionCondition := st.liouvilleInProof_27 varArithmetic liouvilleInProof_8 liouvilleInProof_7
  have congruence : ToBlocksCondition := st.congruence varArithmetic liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_19 liouvilleInProof_20 liouvilleInProof_8 liouvilleInProof_7
  have liouville : Liouville := st.liouville varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_44 liouvilleInProof_3 linearIndependentFintypeCardLe liouvilleInProof_10 liouvilleInProof_21 corner
  have reduction : NumberFieldFinrankCondition := st.reduction varArithmetic liouvilleInProof liouvilleInProof_44 liouvilleInProof_8 liouvilleInProof_7
  have liouvilleInProof_28 : OrderReductionHypothesesDepCondition := st.liouvilleInProof_28 varArithmetic
  have othersInProof : DepStdCondition_2 := st.othersInProof varArithmetic
  have liouvilleInProof_24 : DepOrderReductionHypothesesCondition := st.liouvilleInProof_24 varArithmetic liouvilleInProof_28 othersInProof
  have hPointRepIdentity : DepStdCondition_3 := depFinrankBound liouvilleInProof liouvilleInProof_41 pointRep liouvilleInProof_15 liouvilleInProof_40 liouvilleInProof_42
    liouvilleInProof_36 liouvilleInProof_34 liouvilleInProof_39 liouvilleInProof_37
  have liouvilleInProof_43 : StdOrderReductionHypothesesCondition := st.liouvilleInProof_43 varArithmetic liouvilleInProof_28 othersInProof liouvilleInProof_25 hPointRepIdentity liouvilleInProof_22 liouvilleInProof_23 liouvilleInProof_27 congruence liouville reduction liouvilleInProof_24
  exact liouvilleInProof_43 T (insertRangeSubmodule S b J t (100 * m ^ 3)) s m Q' ⟨liouvilleInProof_74 _ _ _ _ _ _ pre, liouvilleInProof_77 _ _ _ _ _ _ pre,
    liouvilleInProof_78 _ _ _ _ _ _ pre, liouvilleInProof_76 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem powBoundInProof_74 {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem arithmeticConditionAuxiliary (model : HasBinaryGaussianModel) (varArithmetic : VarRepInlConditionLiouvilleData) (st : BirationalData) : AtomRulesTheory.ArithmeticCondition_266 auxiliaryConstant := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := model
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  intro T s m wf tau hk hA he hN hmN J hJImpl
  have hyp : AtomRulesTheory.OrderReductionHypotheses T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, hMulLeQ⟩ := powBoundInProof_74 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliaryConstantUnfold varArithmetic T.n m J nm hJImpl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, effectiveForm_2, subMembership, -⟩ := varArithmetic.leAddRightGood
  obtain ⟨W, rfl, -⟩ := effectiveForm_2 d 2000 2000 (DoubleFactorialPiLeFourTheory.degLog_2 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.liouvilleInProof_18 varArithmetic T.n W.b W.C _ W.c₀ W.J W.t W.containsSpecialLinearLog hQ hMulLeQ t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := subMembership W _ s₁ s₂
  exact varArithmetic_2 varArithmetic st ⟨num, c₀ ▸ W.containsSpecialLinearLog, hQ, n0, hMulLeQ, t₂, sizes⟩ hyp t₃

end Arithmetic.E.RuleSystemTransfer
