module
public import P.RationalPointApproximation.RationalPointSteps.CastFin
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.RationalPointSteps.LogBound
public import P.RationalPointApproximation.RationalPointSteps.DistBound
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.RationalPointApproximation.RationalPointSteps.OnePoint2
public import P.RationalPointApproximation.RationalPointSteps.PowBound2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem resLeDist (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.subalgebraInProof ω)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S)
    (hoff : ∀ v, existsIsUnitFactorial v 0 1 ≠ 0) {u : w.W.M.F} (primeInProof : w.RangeStepCondition u) {carrierInProof_21 : ℝ} (hu : StepCondition u carrierInProof_21) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (hOneBound_25 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (stepInProof_21 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.algebraMapInProof * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.algebraMapInProof * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.EvalGtNcardCondition δ fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
        (∀ v, quantitativeInProof_3 (w.ι P hP) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P),
        s ∉ Set.range nd → (BinaryForms.homogeneousCoords s).1 = 0 → ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
          dist (w.polynomialIdentity P x) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hMinEqMinLeRight : totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
  have hR0Impl : 0 ≤ R := ProdPrimesDvdProdImageTheory.rNonneg_2 hMinEqMinLeRight (hy ⟨0, hk⟩).range
  have hRNonnegIdentity : 0 ≤ carrierInProof_21 := ProdPrimesDvdProdImageTheory.rNonneg_2 hMinEqMinLeRight hu
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have hdSImpl : (Fintype.card w.D : ℝ) ≤ S := w.cardLeAlgebraMap.trans hc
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
    fun v => distBound_45 w (hy v) one_pos hAddEqBy_7
  simp only [mul_one] at hzintInProof_7 hInlBoundBGt hzintInProof_4
  unfold StepCondition_3 at hzintInProof_4
  have hzint : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R' := fun v => ProdPrimesDvdProdImageTheory.supportMonomial_7 (hInlBoundBGt_2 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => AlgebraMapInjectiveElimSomeTheory.onePoint_15 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) with onePointOnePoint_2
  have hnd : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := fun v =>
    AlgebraMapInjectiveElimSomeTheory.supportMonomialEqZero _ (existsIsUnitFactorial v)
  have hInjectiveIdentity_16 : Function.Injective nd := AlgebraMapInjectiveElimSomeTheory.injectiveGtOnePoint_2 hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with spaceInProof_38
  have hZImpl : ∀ v, Z (nd v) = z v := fun v => by simp only [spaceInProof_38, Function.leftInverse_invFun hInjectiveIdentity_16 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with valuationSubringToNNReal
  have hSupportMonomialIdentity_6 : BinaryForms.homogeneousCoords s₀ = (0, 1) := rfl
  have hAddDistinct_4 : ∀ v, existsIsUnitFactorial v 0 0 * (0, 1).1 + existsIsUnitFactorial v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have hOneLeHn : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have listHeightLog : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hh1Impl : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast hHn
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨hVolumeNeTop, hStepConditionEqLift, hSigmaIdentity, evalInProof_2, hEvalGoodReduction, hEval_7, hEval_9⟩ :=
    evalBoundInProof_5 w (p := (0, 1)) existsIsUnitFactorial hdetImpl hap hHn hH hcop listHeightLog hh1Impl hAddDistinct_4 nd hnd Z
      (fun v => by rw [hZImpl]; exact hzintInProof v) (fun v => by rw [hZImpl]; exact hzint v) s₀ (by simp [hSupportMonomialIdentity_6])
  set F := arithmeticAllDegreesForm_2 nd Z R' s₀ with hArgIdentity
  let E : w.SupportMonomialDataMatrixExtData k :=
    { supportMonomialData w existsIsUnitFactorial hdetImpl hap z R' hzint with
      existsIsUnitFactorial := existsIsUnitFactorial
      cast := fun _ => rfl
      one := hdetImpl
      fin := hzintInProof
      H := Hn
      one_le := hHn
      bound := hH }
  have onePointInfty_2 : E.subalgebraMvPolynomial (0, 1) := by
    have h := zeroNeOneMatrix w hdetImpl hap hcop hAddDistinct_4 z R' hzint
    simpa using h
  have hFE : F = E.ringHomBound (0, 1) := by
    have h := matrixSupportMonomialGt w hdetImpl hap hcop hAddDistinct_4 (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [hZImpl]; exact hzint v) (s := s₀) (by simp [hSupportMonomialIdentity_6])
    rw [hArgIdentity]
    unfold arithmeticAllDegreesForm_2
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, BinaryForms.IsIntegerStepWithin (y₁ v) R'), y₁ = z →
        (supportMonomialData w existsIsUnitFactorial hdetImpl hap y₁ R' h₁).ringHomBound (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.ringHomBound (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext hZImpl)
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
  have hMatrixNonnegIdentity : w.RangeStepCondition (t' • u) := by
    refine ⟨primeInProof.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (hstepImpl a).symm⟩
    · rw [hstepImpl]
      exact primeInProof.2 _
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
  have rulesInProof_11 := logBound_78 w hk E onePointInfty_2 (u := t' • u) (R := t * carrierInProof_21) (ρ := realInProof_121) (by rw [hzintInProof_5]; omega)
    hMatrixNonnegIdentity (hu.smul t') hlo hhi
  have hDF : w.heightImpl F ≤ ∑ v, B v + 4 * w.algebraMapInProof * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.algebraMapInProof * (k * t) * (carrierInProof_21 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine rulesInProof_11.trans ?_
    have h1 : ∑ v, w.heightImpl (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => hzDImpl v
    have h2 := HouseAddLeHouseMulLeTheory.logBound_190 (c := w.algebraMapInProof) (k := (k : ℝ)) (carrierInProof_21 := carrierInProof_21) (Hn := (Hn : ℝ)) hAlgebraMapNonneg
      (by exact_mod_cast hk) ht hOneBound_25 hRNonnegIdentity hOneLeHn hAddEqBy_18 hAddEqBy_17
    change _ + w.algebraMapInProof * ((k : ℝ) * realInProof_121) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.algebraMapInProof * k * (t * carrierInProof_21 + 4 * realInProof_121) * Real.log (24 * k * realInProof_121) ≤ _
    linarith
  have hMeanIdentity_2 : |F.firstMoment| ≤ 2 * k := by
    rw [hSigmaIdentity]
    calc |∑ v, (Z (nd v)).firstMoment| ≤ ∑ v, |(Z (nd v)).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [hZImpl]; exact hInlBoundBGt v
      _ = 2 * k := by simp [mul_comm]
  have hValueEqZero_15 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left hAddEqBy_8 hk0Impl.le
  refine ⟨F.shiftByNegFirstMoment, (Ext.IsRat.isMaximalIffAlgebraMap hVolumeNeTop hStepConditionEqLift).mono (by linarith) hDF, ?_⟩
  set mvPolynomialLeCard := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuationLePow_2 => valuationLePow_2.1 ≠ valuationLePow_2.2) with hZModIdentity_6
  set cr : Fin k × Fin k → 𝓞 L := fun valuationLePow_2 => existsIsUnitFactorial valuationLePow_2.1 0 0 * existsIsUnitFactorial valuationLePow_2.2 0 1 - existsIsUnitFactorial valuationLePow_2.1 0 1 * existsIsUnitFactorial valuationLePow_2.2 0 0 with hcrImpl
  have hAddEqCeilLtAddOne_2 : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := TotalDegreeRegularCondition.inductionOnEmptyMem ω mvPolynomialLeCard (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun valuationLePow_2 P => ∀ hP : P ∈ w.submoduleAddSubmonoid, w.ι P hP (cr valuationLePow_2) ≠ 0)
    fun valuationLePow_2 hvw => w.cardNeZero_2 hω (hap (Finset.mem_filter.1 hvw).2)
      (HouseAddLeHouseMulLeTheory.numberFieldLePow_4 (hH valuationLePow_2.1) (hH valuationLePow_2.2)) hAddEqCeilLtAddOne_2
  have hm2Impl := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.submoduleAddSubmonoid, w.ι P hP (existsIsUnitFactorial v 0 1) ≠ 0) fun v _ => w.cardNeZero_2 hω (hoff v) (hH v 0 1) hOneLeHn
  have hMapInjectiveDistinct : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with hLogIdentity_4
  have hK : 0 < K := by positivity
  have hMBound := w.cardGtPairNode hω evalInProof_2 hEvalGoodReduction hEval_7 hK
  have hm := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hm1 hm2Impl) hMBound
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm ?_ ?_
  · have hkS : (k : ℝ) ≤ S := by nlinarith [mul_nonneg hk0Impl.le hR0Impl]
    have hMulIdentity_45 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have hPowEqPowLePowRight_41 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hPowEqPowLePowRight_49 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hPowLeWd : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hLogEqLogNonneg_97 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg hOneLeHn
    have hLogIdentity_3 : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hLogEqLogNonneg_28 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg hAddEqCeilLtAddOne_2
    have e1 : ∑ hCardLog ∈ mvPolynomialLeCard, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply ProdPrimesDvdProdImageTheory.ltOfLtOfLeGcongrLe hS hδ hΛ
      have hcard : (mvPolynomialLeCard.card : ℝ) ≤ S ^ 2 := by
        have h1 : mvPolynomialLeCard.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (mvPolynomialLeCard.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (mvPolynomialLeCard.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul hdSImpl hLogIdentity_3 hLogEqLogNonneg_28 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply ProdPrimesDvdProdImageTheory.ltOfLtOfLeGcongrLe hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul hkS (mul_le_mul hdSImpl differentiableOnEqExp hLogEqLogNonneg_97 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.heightImpl (Z (nd v)) ≤ S := by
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
    have hX : ∑ v, w.heightImpl (Z (nd v)) + w.algebraMapInProof * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hMulEqMulPos_2.le hMulIdentity_45 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL hL0Impl (by positivity)
      have h2 : w.algebraMapInProof * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have hPowIdentity_177 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have hPowEqPowLePowRight_23 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.algebraMapInProof * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.algebraMapInProof * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have e3Impl := HouseAddLeHouseMulLeTheory.powBoundInProof_90 hS hδ hΛ hMulEqMulPos_2 hMulIdentity_45 hd0Impl hdSImpl hX
    have e3' : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.heightImpl (Z (nd v)) +
        w.algebraMapInProof * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [hLogIdentity_4]
      have eeImpl : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [eeImpl]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact e3Impl
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, hdimLe⟩ hP aEqZero_2 hinj mulLeAdd s hs hs1 zzImpl
    have hQ1Impl : Pairwise fun v v' => (w.pairNode P hP).1.ι (existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0) ≠ 0 :=
      fun v v' hvv => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvv⟩) hP
    have hQ2Impl : ∀ v, (w.pairNode P hP).1.ι (existsIsUnitFactorial v 0 0 * (0, 1).1 + existsIsUnitFactorial v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (existsIsUnitFactorial v 0 0 * (0, 1).1 + existsIsUnitFactorial v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set kInProof_2 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun x => w.polynomialIdentity P (z (Function.invFun aEqZero_2 x))
      with hzintInProof_6
    have hPolynomialIdentityIdentity_6 : ∀ v, kInProof_2 (aEqZero_2 v) = w.polynomialIdentity P (z v) := fun v => by
      simp only [hzintInProof_6, Function.leftInverse_invFun hinj v]
    have complexInProof_12 : ∀ v, kInProof_2 (aEqZero_2 v) = w.resInProof (w.pairNode P hP) (Z (nd v)) := fun v => by
      rw [hPolynomialIdentityIdentity_6, hZImpl, w.polynomialIdentityIffValuation hP]
    have polynomialPadicAlgCl_2 := hEval_9 (w.pairNode P hP) hQ1Impl hQ2Impl aEqZero_2 mulLeAdd kInProof_2 complexInProof_12 s
      (by show (BinaryForms.homogeneousCoords s).1 * w.ι P hP 1 = (BinaryForms.homogeneousCoords s).2 * w.ι P hP 0; rw [hs1]; simp)
    have hDistBound_13 : dist (w.resInProof (w.pairNode P hP) F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) ^ 2 ≤
        4 * k * R' * evalInProof_2 (w.pairNode P hP) := polynomialPadicAlgCl_2
    have hint : frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) kInProof_2 s = arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s := by
      unfold arithmeticAllDegreesForm_2
      refine rangeConditionDataEq (P : ℕ) _ kInProof_2 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hPolynomialIdentityIdentity_6]
      exact w.supportMonomialPolynomialIdentity hP (hzint v)
    have hFinrankEqFinrankPos : dist (w.resInProof (w.pairNode P hP) F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) ≤ δ := by
      have hlt : 4 * k * R' * evalInProof_2 (w.pairNode P hP) < δ ^ 2 := by
        have h := hdimLe hP
        rw [hLogIdentity_4, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hValueNonneg.le two_ne_zero
      linarith
    have hd1Impl : dist (w.polynomialIdentity P F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) ≤ δ := by
      rw [w.polynomialIdentityIffValuation hP]
      exact hFinrankEqFinrankPos
    set G := frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) zzImpl s with hGdef
    have hd2Impl : dist (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) G ≤ ∑ v, dist (w.polynomialIdentity P (y v)) (zzImpl (aEqZero_2 v)) + 2 * k := by
      rw [← hint]
      refine (distBound_8 (P : ℕ) _ kInProof_2 zzImpl s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (kInProof_2 (aEqZero_2 v)) (zzImpl (aEqZero_2 v)) ≤ ∑ v, (dist (w.polynomialIdentity P (y v)) (zzImpl (aEqZero_2 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [hPolynomialIdentityIdentity_6]
            have h1 := w.distBound_52 P (z v) (y v)
            have h2 := dist_triangle (w.polynomialIdentity P (z v)) (w.polynomialIdentity P (y v)) (zzImpl (aEqZero_2 v))
            linarith [hzintInProof_7 v]
        _ = ∑ v, dist (w.polynomialIdentity P (y v)) (zzImpl (aEqZero_2 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have hClsIdentity_2 : G.firstMoment = ∑ v, (zzImpl (aEqZero_2 v)).firstMoment := by
      rw [hGdef, sumIdentity_12, Finset.sum_image fun v _ v' _ h => hinj h]
    have hAStrictBound : totalRank ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.polynomialIdentityIdentity_7 P]
    calc dist (w.polynomialIdentity P F).shiftByNegFirstMoment G ≤ dist (w.polynomialIdentity P F).shiftByNegFirstMoment G.shiftByNegFirstMoment + dist G.shiftByNegFirstMoment G := dist_triangle _ _ _
      _ ≤ dist (w.polynomialIdentity P F) G + |G.firstMoment| :=
          add_le_add (L2Filtration.distBound_2 hAStrictBound _ _) (le_of_eq (Lift.distIdentity_7 hAStrictBound G))
      _ ≤ dist (w.polynomialIdentity P F) (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) + dist (arithmeticAllDegreesForm_2 aEqZero_2 kInProof_2 R' s) G + |G.firstMoment| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [hClsIdentity_2]
          linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
