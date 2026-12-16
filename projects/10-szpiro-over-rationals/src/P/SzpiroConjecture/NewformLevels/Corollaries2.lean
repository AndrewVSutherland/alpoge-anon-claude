module
public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

theorem kBound_7 {ε : ℝ} {K : ℕ} (h : NaturalInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem eqZeroOrPosOnePos (hInt : NaturalInequalityAtCondition_2) (hCoeffInProof_8 : CorollariesCondition_15) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : PrimeConditionMaxCondition (1 / 50) (K 49) := by
  have hPowEqPowBound_2 : NaturalInequalityAt (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact hCoeffInProof_8 _ _ (by norm_num) (by norm_num) (kBound_7 hPowEqPowBound_2) (hInt _ _ hPowEqPowBound_2)

theorem factorialInProof_148 (hDiv : FactorialCondition_17) (argumentInProof_25 : CorollariesCondition_241)
    (argumentInProof_24 : CorollariesCondition_178) (argumentInProof_37 : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition)
    (cardCondition_64 : CuspFormTotientCondition) : CuspFormCondition_3 factorialInProof_74 :=
  argumentInProof_24 _ _ (argumentInProof_25 _ argumentInProof_37 hDiv) argumentInProof_9 cardCondition_64 hDiv

theorem logInProof_116 (hLP : CorollariesCondition_118) (hquotInProof_2 : LogCondition_21)
    (hCoeffInProof_12 : LogConditionLogCondition) (sigmaInProof_5 : CorollariesCondition_125) (hSt : CountableConditionCardCondition_2)
    (hCoeffInProof_18 : CorollariesCondition_182) (hSLeSubmoduleCompletion : AnalyticOnNhdMetricCondition_3) (hEqInProof_38 : PowerSeriesCardCondition_2) (scaleInProof_5 : MeromorphicOnMetricCondition_2)
    (qParamInProof_5 : InjectiveCountableCondition) (powLePowRight_3 : CountableCondition_2) (dualInProof_78 : CardCondition_28)
    (argumentInProof_41 : WeierstrassCurvePeriodPairCondition_8) (hTypeInProof_13 : WeierstrassCurvePeriodPairCondition_6) (hE : CuspFormAnalyticOnNhdCondition) (argumentInProof_87 : WeierstrassCurveCuspFormCondition_3) :
    WeierstrassCurvePeriodPairCondition_7 logInProof_42 :=
  hCoeffInProof_18 _ (hSt _ (sigmaInProof_5 _ (hCoeffInProof_12 corollariesInProof_65 (by unfold corollariesInProof_65; norm_num) hSLeSubmoduleCompletion hEqInProof_38 hLP scaleInProof_5 qParamInProof_5
    hquotInProof_2)) powLePowRight_3 dualInProof_78 argumentInProof_41 hTypeInProof_13 hE) argumentInProof_87 hE

theorem logFactorial_7 (hDS : CorollariesCondition_246) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_7 logInProof_42)
    (argumentInProof_24 : CuspFormCondition_3 factorialInProof_74) (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal)
    (hCoeff : WeierstrassCurveCondition) (lKCondition : CuspFormPeriodPairCondition) (argumentInProof_15 : WeierstrassCurvePeriodPairCondition_4) :
    WeierstrassCurvePeriodPairCondition_20 logFactorial_3 :=
  hDS _ _ hCoeffInProof_10 hCoeff hCoeffInProof_13 lKCondition argumentInProof_24 argumentInProof_15

theorem hCoeffInProof (argumentInProof_59 : CorollariesCondition_148)
    (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_7 logInProof_42) (argumentInProof_24 : CuspFormCondition_3 factorialInProof_74)
    (hLogLeZ : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
      WeierstrassCurveIsGloballyMinimal_6 (maxSzpiroIndex K))
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition) (hTypeInProof_11 : WeierstrassCurveCuspFormCondition)
    (lKCondition : CuspFormPeriodPairCondition) (argumentInProof_15 : WeierstrassCurvePeriodPairCondition_4) : NaturalInequalityAtCondition_13 := fun K hK =>
  argumentInProof_59 _ _ _ hCoeffInProof_10 hCoeff hTypeInProof_11 hCoeffInProof_13 lKCondition argumentInProof_24 argumentInProof_15 (hLogLeZ K hK)

theorem subringMembership_44 (hCoeffInProof_16 : CorollariesCondition_56) (liftCondition_217 : CorollariesCondition_221)
    (computableCondition_148 : CorollariesCondition_156) (subringMembership_2 : CorollariesCondition_130) (hCompInProof_12 : CorollariesCondition_218)
    (hCB : FactorialMaxCondition) (hDiv : FactorialCondition_17) (argumentInProof_24 : CuspFormCondition_3 factorialInProof_74)
    (hCoeffInProof_19 : CuspFormMellinConvergentCondition) (argumentInProof_37 : HasSumPeriodicCondition) (argumentInProof_9 : CuspFormENNRealCondition) (modularGroup_3 : MeasurableSetOfComplexCondition) :
    CuspFormIteratedDerivCondition_3 factorialMaxFactorial :=
  hCB _ _ _ (computableCondition_148 _ _ hCoeffInProof_19 (liftCondition_217 _ argumentInProof_37 argumentInProof_9 modularGroup_3 argumentInProof_24) hCoeffInProof_16) subringMembership_2
    (hCompInProof_12 _ hCoeffInProof_19 hDiv hCoeffInProof_16)

theorem hCoeffInProof_5 (hCS : CorollariesCondition_235) (hCB : CuspFormIteratedDerivCondition_3 factorialMaxFactorial)
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition) (argumentInProof_20 : WeierstrassCurveMaxCondition)
    (hCompInProof_8 : WeierstrassCurvePeriodPairCondition_3) : WeierstrassCurvePeriodPairCondition_13 corollariesInProof_109 :=
  hCS _ hCoeffInProof_10 hCoeff hCB argumentInProof_20 hCompInProof_8

theorem hCoeffInProof_6 (hSM : CorollariesCondition_159) (injectiveAlgebraMap_25 : CorollariesCondition_122)
    (hASImpl : CorollariesCondition_185) (hNB : CorollariesCondition_183) (branchInProof_26 : CorollariesCondition_207)
    (argumentInProof_2 : CorollariesCondition_222) (hCB : CuspFormIteratedDerivCondition_3 factorialMaxFactorial)
    (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_7 logInProof_42)
    (hdescInProof_3 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_7 (maxInProof_19 K))
    (argumentInProof_11 : ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst K))
    (stdAddCharInProof_10 : ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → IsOfFinAddOrderCardCondition (maxFactorial_2 K))
    (hInt : NaturalInequalityAtCondition_2) (hCoeffInProof_8 : CorollariesCondition_15) (rpowNonneg_2 : WeierstrassCurveIsGloballyMinimal_2)
    (arithmeticCondition_174 : TendstoNaiveHeightCondition) (hconvInProof : CorollariesCondition_25) (argumentInProof_32 : MatrixIsSymmCondition_4)
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition) (hCoeffInProof_11 : WeierstrassCurvePrimeCondition)
    (hTypeInProof_11 : WeierstrassCurveCuspFormCondition) (hCV : WeierstrassCurveCuspFormCondition_2) (argumentInProof_20 : WeierstrassCurveMaxCondition) :
    NaturalInequalityAtMaxCondition := by
  intro K hK
  have hS := eqZeroOrPosOnePos hInt hCoeffInProof_8 hK
  have hCompInProof_8 := hSM rpowNonneg_2 arithmeticCondition_174
  have hL : PrimeConditionIsOfFinAddOrder_2 (1 / (maxRangeFactorial (K 49) : ℝ)) := argumentInProof_11 _ hS
  have updateInProof_19 : WeierstrassCurveIsGloballyMinimal_23 (corollariesInProof_127 K) := injectiveAlgebraMap_25 _ _ hCompInProof_8 hconvInProof hL argumentInProof_32
  have hA : WeierstrassCurvePeriodPairCondition_24 (maxMaxFactorial_2 K) :=
    hASImpl _ _ _ _ _ hCoeffInProof_10 hCoeff hTypeInProof_11 hCB (hdescInProof_3 K hK) hCompInProof_8 (stdAddCharInProof_10 _ hS) updateInProof_19
  exact ⟨hA, hNB _ _ _ _ hCoeffInProof_10 hCoeff hCoeffInProof_11 hTypeInProof_11 hCoeffInProof_13 hCV argumentInProof_2 hCB (hdescInProof_3 K hK),
    branchInProof_26 _ _ _ hA argumentInProof_20 hCompInProof_8 hconvInProof hL argumentInProof_32, updateInProof_19⟩

theorem hCoeffInProof_3 (hSM : CorollariesCondition_159) (injectiveAlgebraMap_25 : CorollariesCondition_122)
    (hSB : CorollariesCondition_262) (emptyInProof_10 : CorollariesCondition_213)
    (argumentInProof_2 : CorollariesCondition_222) (hCB : CuspFormIteratedDerivCondition_3 factorialMaxFactorial)
    (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_7 logInProof_42)
    (hdescInProof_3 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_7 (maxInProof_19 K))
    (argumentInProof_11 : ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → PrimeConditionIsOfFinAddOrder_2 (jumpVojtaConst K))
    (stdAddCharInProof_10 : ∀ K : ℕ, PrimeConditionMaxCondition (1 / 50) K → IsOfFinAddOrderCardCondition (maxFactorial_2 K))
    (hInt : NaturalInequalityAtCondition_2) (hCoeffInProof_8 : CorollariesCondition_15) (rpowNonneg_2 : WeierstrassCurveIsGloballyMinimal_2)
    (arithmeticCondition_174 : TendstoNaiveHeightCondition) (hconvInProof : CorollariesCondition_25) (argumentInProof_32 : MatrixIsSymmCondition_4)
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition) (hCoeffInProof_11 : WeierstrassCurvePrimeCondition)
    (hTypeInProof_11 : WeierstrassCurveCuspFormCondition) (hCV : WeierstrassCurveCuspFormCondition_2) : NaturalInequalityAtCondition_16 := by
  intro K hK
  have hS := eqZeroOrPosOnePos hInt hCoeffInProof_8 hK
  have hCompInProof_8 := hSM rpowNonneg_2 arithmeticCondition_174
  have hL : PrimeConditionIsOfFinAddOrder_2 (1 / (maxRangeFactorial (K 49) : ℝ)) := argumentInProof_11 _ hS
  have updateInProof_19 : WeierstrassCurveIsGloballyMinimal_23 (corollariesInProof_127 K) := injectiveAlgebraMap_25 _ _ hCompInProof_8 hconvInProof hL argumentInProof_32
  exact ⟨hSB _ _ _ _ _ _ _ hCoeffInProof_10 hCoeff hCoeffInProof_11 hTypeInProof_11 hCoeffInProof_13 hCV argumentInProof_2 hCB (hdescInProof_3 K hK) hCompInProof_8
    (stdAddCharInProof_10 _ hS) updateInProof_19, emptyInProof_10 _ _ hCompInProof_8 hconvInProof hL argumentInProof_32⟩

theorem corollariesInProof_288 (hCA : CorollariesCondition_205)
    (dualInProof_85 : NaturalInequalityAtCondition_13) (argumentInProof_23 : NaturalInequalityAtMaxCondition) (hTypeInProof_10 : WeierstrassCurvePeriodPairCondition)
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeffInProof_24 : CuspFormPrimeConditionCondition) (hTypeInProof_11 : WeierstrassCurveCuspFormCondition)
    (powLePowRight_3 : WeierstrassCurvePrimeCondition_2) : NaturalInequalityAtCondition_20 := fun K hK hMod =>
  hCA _ _ hTypeInProof_10 hCoeffInProof_10 hCoeffInProof_24 hTypeInProof_11 powLePowRight_3 (dualInProof_85 K hK) (argumentInProof_23 K hK).1 hMod

end Corollaries
