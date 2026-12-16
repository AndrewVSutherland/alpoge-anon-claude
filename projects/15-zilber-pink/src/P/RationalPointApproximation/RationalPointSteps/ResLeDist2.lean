module
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.BoxShearEstimates.LogBound
public import P.RationalPointApproximation.RationalPointSteps.LatStep
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

set_option maxHeartbeats 800000 in
open Classical in
theorem resLeDist (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S) (hoff : ∀ v, existsIsUnitFactorial v 0 1 ≠ 0)
    {u : A.M.F} (primeInProof : A.IsFiniteStepGenerated u) {carrierInProof_21 : ℝ} (hu : StepCondition u carrierInProof_21) {t ρ₀ : ℝ} (ht : 1 ≤ t) (hOneBound_25 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (stepInProof_21 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.EvalGtNcardCondition δ fun P => ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
        (∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
        (BinaryForms.homogeneousCoords s).1 = 0 → ∀ z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F,
          dist (A.reduceFiltration P w) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hR0Impl : 0 ≤ R := ProdPrimesDvdProdImageTheory.rNonneg_2 (subEqOne A) (hy ⟨0, hk⟩).range
  have hRNonnegIdentity : 0 ≤ carrierInProof_21 := ProdPrimesDvdProdImageTheory.rNonneg_2 (subEqOne A) hu
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with resCoeff
  have hAddEqBy_7 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [resCoeff]
    push_cast
    linarith
  have hAddEqBy_8 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hR0Impl
    rw [resCoeff]
    push_cast
    linarith
  choose z hzintInProof hInlBoundBGt_2 hzDImpl hzintInProof_7 hInlBoundBGt hzintInProof_4 using
    fun v => distBound_45 hA (hy v) one_pos hAddEqBy_7
  simp only [mul_one] at hzintInProof_7 hInlBoundBGt hzintInProof_4
  unfold StepCondition_3 at hzintInProof_4
  have hzint : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R' := fun v => ProdPrimesDvdProdImageTheory.supportMonomial_7 (hInlBoundBGt_2 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => ProdPrimesDvdProdImageTheory.onePoint_15 (existsIsUnitFactorial v) with onePointOnePoint_2
  have hnd : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := fun v => ProdPrimesDvdProdImageTheory.mvPolynomialSupportMonomial (existsIsUnitFactorial v)
  have hInjectiveIdentity_16 : Function.Injective nd := ProdPrimesDvdProdImageTheory.injectiveGtOnePoint_2 hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with spaceInProof_38
  have hZImpl : ∀ v, Z (nd v) = z v := fun v => by simp only [spaceInProof_38, Function.leftInverse_invFun hInjectiveIdentity_16 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with valuationSubringToNNReal
  have hSupportMonomialIdentity_6 : BinaryForms.homogeneousCoords s₀ = (0, 1) := rfl
  have hAddDistinct_4 : ∀ v, existsIsUnitFactorial v 0 0 * (0, 1).1 + existsIsUnitFactorial v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨hVolumeNeTop, hStepConditionEqLift, hSigmaIdentity, evalInProof_2, hEvalGoodReduction, hEval_7, hEval_9⟩ :=
    evalBoundInProof_5 (p := (0, 1)) hA existsIsUnitFactorial hdetImpl hap hH (by simp [isCoprime_zero_left]) hAddDistinct_4 nd hnd Z
      (fun v => by rw [hZImpl]; exact hzintInProof v) (fun v => by rw [hZImpl]; exact hzint v) s₀ (by simp [hSupportMonomialIdentity_6])
  set F := arithmeticAllDegreesForm_2 nd Z R' s₀ with hArgIdentity
  let E : A.SupportMonomialDataMatrixDegData k :=
    { g := fun v => intMatrixCast ℚ (existsIsUnitFactorial v)
      det := fun v => by
        have h := hdetImpl v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((existsIsUnitFactorial v 0 0 : ℚ) * existsIsUnitFactorial v 1 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      pairwise_point_ne := fun v w hvw => by
        change ((existsIsUnitFactorial v 0 0 : ℚ) * existsIsUnitFactorial w 0 1) ≠ existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      existsIsUnitFactorial := existsIsUnitFactorial
      cast := fun _ => rfl
      one := hdetImpl
      fin := hzintInProof
      H := Hn
      bound := hH }
  have onePointInfty_2 : E.subalgebraMvPolynomial (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (existsIsUnitFactorial v 0 0 : ℚ) * 0 + (existsIsUnitFactorial v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.ringHomBound (0, 1) := by
    rw [hArgIdentity]
    unfold arithmeticAllDegreesForm_2
    rw [rangeConditionSubsetRflGt E.toData _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (hZImpl v).symm)
      (fun v => le_rfl) s₀, hSupportMonomialIdentity_6]
    exact E.toData.stepIdentityUnusedVariablesEq onePointInfty_2
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with hboundInProof_2
  have hHzint_2 : (t' : ℝ) = t := rfl
  have hMulNeZeroDistinct_3 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [hHzint_2, NNReal.coe_zero] at this
    linarith
  have ht0Impl : 0 < t := by linarith
  set realInProof_121 : ℕ := ⌈t * ρ₀⌉₊ + 2 with hzintInProof_5
  have hAddEqBy_18 : t * ρ₀ + 2 ≤ (realInProof_121 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [hzintInProof_5]
    push_cast
    linarith
  have hAddEqBy_17 : (realInProof_121 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [hzintInProof_5]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht hOneBound_25
    linarith
  have hstepImpl : ∀ a, (t' • u).step a = u.step (a / t) := fun a => L2Filtration.stepBoundInProof hMulNeZeroDistinct_3 u a
  have hlo : ∀ v a, ((t' • u).shift (-(realInProof_121 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [L2Filtration.natAbsEqStep, hstepImpl]
    refine le_trans (u.anti ?_) (le_trans (stepInProof_21 v (a + 2)).1 ((hzintInProof_4 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) ht0Impl.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).shift (realInProof_121 : ℝ)).step a := by
    intro v a
    rw [L2Filtration.natAbsEqStep, hstepImpl]
    refine le_trans ((hzintInProof_4 v) a).2 (le_trans (stepInProof_21 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) ht0Impl.le
  have rulesInProof_11 := logBound_78 d hk E onePointInfty_2 (u := t' • u) (R := t * carrierInProof_21) (ρ := realInProof_121) (by rw [hzintInProof_5]; omega)
    (primeInProof.smul t') (hu.smul t') hlo hhi
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have hMulPosIdentity_4 : (1 : ℝ) ≤ realInProof_121 := by linarith [mul_pos ht0Impl (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine rulesInProof_11.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => hzDImpl v
    have sqrtInProof_22 : (k : ℝ) * realInProof_121 ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * realInProof_121 ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left hAddEqBy_17 hk0Impl.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * realInProof_121) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * realInProof_121) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * realInProof_121) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * realInProof_121 := by positivity
        calc ((k : ℝ) * realInProof_121) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 sqrtInProof_22 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * carrierInProof_21 + 4 * realInProof_121) * Real.log (24 * k * realInProof_121) ≤
        80 * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * realInProof_121 := by positivity
      have logInProof_152 : Real.log (24 * k * realInProof_121) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have hLogNonneg : 0 ≤ Real.log (24 * k * realInProof_121) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) hMulPosIdentity_4
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * carrierInProof_21 + 4 * realInProof_121) := by positivity
      have hb : (k : ℝ) * (t * carrierInProof_21 + 4 * realInProof_121) ≤ k * t * (carrierInProof_21 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * carrierInProof_21 + 4 * realInProof_121) * Real.log (24 * k * realInProof_121)
          = 80 * ((k : ℝ) * (t * carrierInProof_21 + 4 * realInProof_121)) * Real.log (24 * k * realInProof_121) := by ring
        _ ≤ 80 * (k * t * (carrierInProof_21 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) logInProof_152 hLogNonneg (by positivity)
        _ = 80 * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have hMeanIdentity_2 : |F.firstMoment| ≤ 2 * k := by
    rw [hSigmaIdentity]
    calc |∑ v, (Z (nd v)).firstMoment| ≤ ∑ v, |(Z (nd v)).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [hZImpl]; exact hInlBoundBGt v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, StepCondition x r → r ≤ r' → StepCondition x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have hValueEqZero_15 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left hAddEqBy_8 hk0Impl.le
  refine ⟨F.shiftByNegFirstMoment, ⟨hVolumeNeTop.natAbsInProof _, L2Filtration.valueEqZero_13 (subEqOne A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (hStepConditionEqLift.natAbsInProof (-F.firstMoment)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.shiftByNegFirstMoment = d.D F := by simpa [L2Filtration.shiftByNegFirstMoment] using d.natAbsEqMul_2 1 (-F.firstMoment) F
    rw [hc]
    exact hDF
  set mvPolynomialLeCard := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuationLePow_2 => valuationLePow_2.1 ≠ valuationLePow_2.2) with hZModIdentity_6
  set cr : Fin k × Fin k → ℤ := fun valuationLePow_2 => existsIsUnitFactorial valuationLePow_2.1 0 0 * existsIsUnitFactorial valuationLePow_2.2 0 1 - existsIsUnitFactorial valuationLePow_2.1 0 1 * existsIsUnitFactorial valuationLePow_2.2 0 0 with hcrImpl
  have hm1 := TotalDegreeRegularCondition.inductionOnEmptyMem ω mvPolynomialLeCard (fun valuationLePow_2 => Real.log |(cr valuationLePow_2 : ℝ)| / ω.Λ)
    (fun valuationLePow_2 P => ¬ ((P : ℕ) : ℤ) ∣ cr valuationLePow_2)
    fun valuationLePow_2 hvw => ProdPrimesDvdProdImageTheory.logLeSubmodule_2 ω (hap (Finset.mem_filter.1 hvw).2)
  have hm2Impl := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun v => Real.log |(existsIsUnitFactorial v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 1) fun v _ => ProdPrimesDvdProdImageTheory.logLeSubmodule_2 ω (hoff v)
  have hMapInjectiveDistinct : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with hLogIdentity_4
  have hK : 0 < K := by positivity
  have hMBound := TotalDegreeRegularCondition.mulGt ω evalInProof_2 hEvalGoodReduction hK (hEval_7 ω.S)
  have hm := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hm1 hm2Impl) hMBound
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm ?_ ?_
  · have hkS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hk0Impl.le hR0Impl]
    have hMulIdentity_45 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have hPowEqPowLePowRight_41 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hPowEqPowLePowRight_49 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ valuationLePow_2 ∈ mvPolynomialLeCard, Real.log |(cr valuationLePow_2 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply ProdPrimesDvdProdImageTheory.ltOfLtOfLeGcongrLe hS hδ hΛ
      have hcard : (mvPolynomialLeCard.card : ℝ) ≤ S ^ 2 := by
        have h1 : mvPolynomialLeCard.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (mvPolynomialLeCard.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ valuationLePow_2 ∈ mvPolynomialLeCard, Real.log |(cr valuationLePow_2 : ℝ)| ≤ ∑ valuationLePow_2 ∈ mvPolynomialLeCard, (1 + 2 * S) :=
            Finset.sum_le_sum fun valuationLePow_2 hvw =>
              (ProdPrimesDvdProdImageTheory.logBound_166 hHn (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = mvPolynomialLeCard.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(existsIsUnitFactorial v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply ProdPrimesDvdProdImageTheory.ltOfLtOfLeGcongrLe hS hδ hΛ
      calc ∑ v, Real.log |(existsIsUnitFactorial v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (ProdPrimesDvdProdImageTheory.logBound_142 (hH v) (hoff v)).trans differentiableOnEqExp
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right hkS hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [hZImpl]
      exact (Finset.sum_le_sum fun v _ => hzDImpl v).trans hB
    have hMulEqMulPos_2 : (0 : ℝ) < k * R' := mul_pos hk0Impl hMapInjectiveDistinct
    have hL0Impl : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) hMulEqMulPos_2.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos hMulEqMulPos_2
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hMulEqMulPos_2.le hMulIdentity_45 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL hL0Impl (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have hPadicAlgCl : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have e3Impl := ProdPrimesDvdProdImageTheory.powBoundInProof_90 hS hδ hΛ hMulEqMulPos_2 hMulIdentity_45 hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, hdimLe⟩ aEqZero_2 hinj mulLeAdd s hs hs1 zzImpl
    have hQ1Impl : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have hQ2Impl : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * (0, 1).1 + existsIsUnitFactorial v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set kInProof_2 : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F := fun x => A.reduceFiltration P (z (Function.invFun aEqZero_2 x))
      with hzintInProof_6
    have complexInProof_12 : ∀ v, kInProof_2 (aEqZero_2 v) = A.reduceFiltration P (Z (nd v)) := fun v => by
      simp only [hzintInProof_6, Function.leftInverse_invFun hinj v, hZImpl]
    have polynomialPadicAlgCl_2 := hEval_9 P hQ1Impl hQ2Impl aEqZero_2 mulLeAdd kInProof_2 complexInProof_12 s (by simp [hs1])
    have hint : frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) kInProof_2 s = arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s := by
      unfold arithmeticAllDegreesForm_2
      refine rangeConditionDataEq (P : ℕ) _ kInProof_2 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [complexInProof_12, hZImpl]
      exact ArithmeticGaussianGeometry.supportMonomialRes P (hzint v)
    have hd1Impl : dist (A.reduceFiltration P F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) ≤ δ := by
      have hlt : 4 * k * R' * evalInProof_2 P < δ ^ 2 := by
        have h := hdimLe
        rw [hLogIdentity_4, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hValueNonneg.le two_ne_zero
      linarith
    set G := frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) zzImpl s with hGdef
    have hd2Impl : dist (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) G ≤ ∑ v, dist (A.reduceFiltration P (y v)) (zzImpl (aEqZero_2 v)) + 2 * k := by
      rw [← hint]
      refine (distBound_8 (P : ℕ) _ kInProof_2 zzImpl s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (kInProof_2 (aEqZero_2 v)) (zzImpl (aEqZero_2 v)) ≤ ∑ v, (dist (A.reduceFiltration P (y v)) (zzImpl (aEqZero_2 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [complexInProof_12, hZImpl]
            have h1 := distBound_3 P (z v) (y v)
            have h2 := dist_triangle (A.reduceFiltration P (z v)) (A.reduceFiltration P (y v)) (zzImpl (aEqZero_2 v))
            linarith [hzintInProof_7 v]
        _ = ∑ v, dist (A.reduceFiltration P (y v)) (zzImpl (aEqZero_2 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have hClsIdentity_2 : G.firstMoment = ∑ v, (zzImpl (aEqZero_2 v)).firstMoment := by
      rw [hGdef, sumIdentity_12, Finset.sum_image fun v _ w _ h => hinj h]
    have hAStrictBound : totalRank ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.resIdentity_6]
    calc dist (A.reduceFiltration P F).shiftByNegFirstMoment G ≤ dist (A.reduceFiltration P F).shiftByNegFirstMoment G.shiftByNegFirstMoment + dist G.shiftByNegFirstMoment G := dist_triangle _ _ _
      _ ≤ dist (A.reduceFiltration P F) G + |G.firstMoment| :=
          add_le_add (L2Filtration.distBound_2 hAStrictBound _ _) (le_of_eq (Lift.distIdentity_7 hAStrictBound G))
      _ ≤ dist (A.reduceFiltration P F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) + dist (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) G + |G.firstMoment| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [hClsIdentity_2]
          linarith

end ZeroFreeHalfPlane
