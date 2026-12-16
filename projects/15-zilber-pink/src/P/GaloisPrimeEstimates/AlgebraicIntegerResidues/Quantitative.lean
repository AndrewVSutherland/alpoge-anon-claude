module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
import P.ResidueConePoints.ProjectiveLinePoints.DistLeMatrix2
import P.ResidueConePoints.CoordinateUpdates.NodupNone
public import P.RationalPointApproximation.RationalPointSteps.CastFin
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardLeAnalyticAt
import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.RationalPointApproximation.PlaceApproximation.IsRatExt
import P.GaloisPrimeEstimates.ParameterInequalities.NumberFieldIdentity
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep
import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem quantitativeInProof_15 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, MeasurableCondition n (b i)) (hOneLeMatrix : 1 ≤ matrixInProof_20)
    (hMatrixBound_2 : ∀ i m μ, (b i m μ : ℝ) ≤ matrixInProof_20) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), lab) m μ ≤ b (none, lab) m μ ∧
      b (none, lab) (m + 1) μ ≤ b (some (.inr j), lab) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / k ≤ (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ∧
      (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.subalgebraInProof ω) (hAlgebraMapLeT : w.algebraMapInProof ≤ T)
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (u : 𝓞 L) (hu : ∀ v, lab • u ≠ ((cN v : ℤ) : 𝓞 L)) (logNumberField_4 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.fractionRingAlgebraMap P 1 (lab • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : BinaryForms.Data w.W.M k) (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hD : ∀ v, w.heightImpl (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n τ E V → dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
        (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : MixedSampleSpace → 𝓞 L} {τ₀ τ' realInProof_108 : ℝ} (locInl : Loc V₀)
    (hInrDistinct : eventProbability (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.firstMoment = 0) (hxA : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx : ω.EvalGtNcardCondition realInProof_108 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n b E') ≤ e)
    (hε : realInProof_108 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (((lab • u : 𝓞 L) : L), 1)).shiftByNegFirstMoment) x ≤ 3 * (e₁ + e) + 2 * matrixInProof_20 * T / k + 10 := by
  classical
  have hk0Impl : 0 < k := by omega
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk0Impl
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.heightNonneg (hfin ⟨0, hk0Impl⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hR0Impl : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk0Impl⟩)
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := lab • u with ha
  set existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => matrixInProof_31 ((cN v : ℤ) : 𝓞 L) with hgzImpl
  have hNormLeX : ∀ v, existsIsUnitFactorial v 0 0 = 1 ∧ existsIsUnitFactorial v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ existsIsUnitFactorial v 1 0 = 0 ∧ existsIsUnitFactorial v 1 1 = 1 :=
    fun v => NodupFlatMapNodupSingletonTheory.matrixIdentity_312 (cN v)
  set recInl : ℕ := Finset.univ.sup D.R with idealAbsNorm_16
  have hRecInlEqLeSup : ∀ v, D.R v ≤ recInl := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have hOneBound_27 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have hInjectiveEqOnePoint : Function.Injective nd := fun v v' h => hOneBound_27 (OnePoint.coe_injective h)
  set isAlgebraicIff : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with onePoint_37
  have hZcLeLog_2 : ∀ v, isAlgebraicIff (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [onePoint_37, dif_pos hex]
    rw [hInjectiveEqOnePoint hex.choose_spec]
  have hOnePointEqGam : D.saturatedFiltration.fiber (((a : 𝓞 L) : L), 1) = arithmeticAllDegreesForm_2 nd isAlgebraicIff recInl (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold arithmeticAllDegreesForm_2
    rw [rangeConditionSubsetRflGt D (Finset.univ.image nd) isAlgebraicIff recInl nd (by simp) (fun v => by
      simp [BinaryForms.Data.natDegreeNeEval, hg, toF, matrixInProof_31, hnd, BinaryForms.homogeneousCoords]) (fun v => (hZcLeLog_2 v).symm) hRecInlEqLeSup]
    rfl
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (hNormLeX v).1, (hNormLeX v).2.1, (hNormLeX v).2.2.1, (hNormLeX v).2.2.2]
    ring
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := by
    intro v v' hvv h
    rw [(hNormLeX v).1, (hNormLeX v').2.1, (hNormLeX v).2.1, (hNormLeX v').1] at h
    apply hvv
    apply hOneBound_27
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with hHc
  set HomogeneousStdElimFderivData : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with valuationAeval
  set Hn : ℕ := Hc * HomogeneousStdElimFderivData with houseInProof_18
  have hValuationIdentity_29 : 1 ≤ Hc := by omega
  have hValuationIdentity_31 : 1 ≤ HomogeneousStdElimFderivData := by omega
  have hOneLeHn : 1 ≤ Hn := one_le_mul hValuationIdentity_29 hValuationIdentity_31
  have hLeMulOfPosRightIdentity_2 : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc hValuationIdentity_31
  have hLeMulOfPosLeftIdentity_4 : (HomogeneousStdElimFderivData : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left HomogeneousStdElimFderivData hValuationIdentity_29
  have hH : ∀ v i l, NumberField.house ((existsIsUnitFactorial v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := NodupFlatMapNodupSingletonTheory.matrixEqNatAbs (L := L) (cN v) i l
    change NumberField.house ((matrixInProof_31 ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, NodupFlatMapNodupSingletonTheory.numberFieldEqNatAbs]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [hHc]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) hLeMulOfPosRightIdentity_2
  have hNumberFieldIdentity : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ hLeMulOfPosLeftIdentity_4
    rw [valuationAeval]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast hOneLeHn
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * a + existsIsUnitFactorial v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(hNormLeX v).1, (hNormLeX v).2.1] at h
    exact hu v (by linear_combination h)
  have hAlgebraMapIdentity_34 : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [quantitativeInProof_3, (hNormLeX v).1, (hNormLeX v).2.1, hnd, BinaryForms.homogeneousCoords]
  have hEmptyVal : ∀ v, w.RangeStepCondition (isAlgebraicIff (nd v)) := fun v => by rw [hZcLeLog_2]; exact hfin v
  have hIntIdentity : ∀ v, BinaryForms.IsIntegerStepWithin (isAlgebraicIff (nd v)) recInl := fun v => by rw [hZcLeLog_2]; exact (D.int v).mono (hRecInlEqLeSup v)
  obtain ⟨hFf, hLinearIndependentGt, monicInProof_34, evalInProof_2, hEvalGoodReduction, hEvalEvalBound, hEvalGoodReduction_2⟩ := evalBoundInProof_5 w existsIsUnitFactorial hdetImpl hap hOneLeHn hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal hIntIdentity (((a : 𝓞 L) : L) : OnePoint L) (by simp [BinaryForms.homogeneousCoords])
  have hcomapEq := heightBound_12 w existsIsUnitFactorial hdetImpl hap hOneLeHn hH a (fun v => by simpa using hoff v) nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal
    hIntIdentity (((a : 𝓞 L) : L) : OnePoint L) (by simp [BinaryForms.homogeneousCoords])
  set F := arithmeticAllDegreesForm_2 nd isAlgebraicIff recInl (((a : 𝓞 L) : L) : OnePoint L) with hArgIdentity
  rw [hOnePointEqGam]
  have recInl_5 : (recInl : ℝ) ≤ R := by
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ D.R
    have e : (recInl : ℝ) = D.R v := by rw [idealAbsNorm_16, hvImpl]
    rw [e]
    exact hR v
  have hLogIdentity_199 : Real.log Hc ≤ T := NodupFlatMapNodupSingletonTheory.logLeT_3 hk0Impl cN differentiableOnEqExp
  have logHeightInProof_13 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := IsGaloisHouseTheory.numberFieldIdentity lab u
  have hLogIdentity_159 : Real.log HomogeneousStdElimFderivData ≤ T + 1 := NodupFlatMapNodupSingletonTheory.oneLeEvalIdentity hNumberFieldIdentity (by rw [logHeightInProof_13]; exact logNumberField_4)
  have hHcNonneg : (0 : ℝ) < Hc := by exact_mod_cast hValuationIdentity_29
  have hHouse : (0 : ℝ) < HomogeneousStdElimFderivData := by exact_mod_cast hValuationIdentity_31
  have hLogLeT_3 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * HomogeneousStdElimFderivData := by rw [houseInProof_18]; push_cast; ring
    rw [e, Real.log_mul hHcNonneg.ne' hHouse.ne']
    linarith only [hLogIdentity_199, hLogIdentity_159]
  have hHouse_2 : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn
  have realInProof_46 : (0 : ℝ) < Hn := by linarith only [hHouse_2]
  obtain ⟨subringMvPolynomial, hAddIdentity_10⟩ : ∃ subringMvPolynomial : ℝ, subringMvPolynomial = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have hValueNonneg_27 : subringMvPolynomial ^ 10 ≤ ω.Λ := by rw [hAddIdentity_10]; exact hΛ
  have hRecInlIdentity : (recInl : ℝ) = 0 ∨ 1 ≤ (recInl : ℝ) := by
    rcases Nat.eq_zero_or_pos recInl with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hopt : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨hLe_79, hHouse_23, hHouse_25, hEmptyVal_3, hCBound_6, hRS, hDBound_3, hL, hMulNonnegIdentity_7, hL2, hPowEqPowLePowLeft_14⟩ :=
    NodupFlatMapNodupSingletonTheory.sqrtBound (by exact_mod_cast hk) hRecInlIdentity recInl_5 hB0 hT hAlgebraMapLeT hDNonneg hopt hcard hHouse_2 hLogLeT_3 hNumberFieldIdentity hp₁ hAddIdentity_10
  have hSPos : 0 < subringMvPolynomial := by linarith only [hLe_79]
  have hSLeMul_2 : ∑ v, w.heightImpl (isAlgebraicIff (nd v)) ≤ k * B := by
    calc ∑ v, w.heightImpl (isAlgebraicIff (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hZcLeLog_2]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ recInl := Nat.cast_nonneg _
  have hRecInlEqMulNonneg : (0 : ℝ) ≤ k * recInl := mul_nonneg hValueEqZero_15.le hRecInlEqCastNonneg
  have mvPolynomialInProof_11 : subringMvPolynomial ≤ subringMvPolynomial ^ 4 := le_self_pow₀ (by linarith only [hLe_79]) (by norm_num)
  have hDF : w.heightImpl F ≤ 2 * subringMvPolynomial ^ 4 := by
    have h := NodupFlatMapNodupSingletonTheory.cardLeAnalyticAt hCBound_6 hRecInlEqMulNonneg hHouse_23 hPowEqPowLePowLeft_14 hL2
    linarith only [hcomapEq, hSLeMul_2, h, hHouse_25, mvPolynomialInProof_11]
  have hm : totalRank (w.W.M.Sub Unit) = 1 := IntegralNonposBasicTheory.matrixIdentity_7 _
  have hSigmaIdentity : |F.firstMoment| ≤ k * recInl := (hLinearIndependentGt.filterLeB hm).2
  have hHeightEqHeightNonneg : 0 ≤ w.heightImpl F := w.heightNonneg hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hNNRealIdentity_3 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hOneStrictBound_3 : (κ : ℝ) ≤ 1 := by rw [hNNRealIdentity_3]; exact inv_le_one_of_one_le₀ hk1Impl
  have hHxIdentity : w.IsRat (κ • F.shiftByNegFirstMoment) (2 * recInl) (2 * subringMvPolynomial ^ 4) := by
    refine ((Ext.IsRat.isMaximalIffAlgebraMap hFf hLinearIndependentGt).smul κ).mono ?_ ?_
    · rw [hNNRealIdentity_3, inv_mul_le_iff₀ hValueEqZero_15]
      linarith only [hSigmaIdentity]
    · have := mul_le_mul_of_nonneg_right hOneStrictBound_3 hHeightEqHeightNonneg
      linarith only [this, hDF]
  have hIsIntegralEqIsIntegralAlgHomIff : w.IsHomogeneousSubalgebraCondition (κ • F.shiftByNegFirstMoment) (2 * recInl) (2 * subringMvPolynomial ^ 4) 0 := ⟨_, hHxIdentity, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * subringMvPolynomial) := ⟨_, rfl⟩
  have hCoefficientNormEqMulPos : 0 < K := by rw [hK]; positivity
  have hSK : subringMvPolynomial * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨BbImpl, hBBound_6⟩ : ∃ BbImpl : ℝ, BbImpl = 2 * subringMvPolynomial * (subringMvPolynomial + subringMvPolynomial ^ 4) := ⟨_, rfl⟩
  have hEvalEqBy_3 : ∀ T' : Finset (valuationSubringInProof L), ∑ q ∈ T', evalInProof_2 q * w.logCard q ≤ BbImpl := by
    intro T'
    refine (hEvalEvalBound T').trans ?_
    have h1 := NodupFlatMapNodupSingletonTheory.cardLeAnalyticAt hCBound_6 hRecInlEqMulNonneg hHouse_23 hMulNonnegIdentity_7 hL
    have h2 : ∑ v, w.heightImpl (isAlgebraicIff (nd v)) + w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 * Real.log (2 * Hn * k * recInl) ≤
        subringMvPolynomial + subringMvPolynomial ^ 4 := by linarith only [h1, hSLeMul_2, hHouse_25]
    have h3 : 2 * (k : ℝ) * recInl ≤ 2 * subringMvPolynomial := by linarith only [hHouse_23]
    rw [hBBound_6]
    calc 2 * (k : ℝ) * recInl * (∑ v, w.heightImpl (isAlgebraicIff (nd v)) + w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 * Real.log (2 * Hn * k * recInl))
        ≤ 2 * (k : ℝ) * recInl * (subringMvPolynomial + subringMvPolynomial ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * subringMvPolynomial * (subringMvPolynomial + subringMvPolynomial ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hPowBound_77 : ∀ i : ℕ, i ≤ 6 → subringMvPolynomial ^ i ≤ subringMvPolynomial ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [hLe_79]) hi
  have hmk0 := w.cardGtPairNode hω evalInProof_2 hEvalGoodReduction hEvalEqBy_3 hCoefficientNormEqMulPos
  have hmkImpl : ω.EvalGtNcardCondition (1 / 8) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, evalInProof_2 (w.pairNode P hP) < K := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hmk0 ?_ (fun P _ h => h)
    rw [hK]
    refine NodupFlatMapNodupSingletonTheory.expLePow hLe_79 hValueNonneg_27 ?_
    have h1 : (Fintype.card w.D : ℝ) * BbImpl ≤ subringMvPolynomial * BbImpl := mul_le_mul_of_nonneg_right hDBound_3 (by rw [hBBound_6]; positivity)
    have e : subringMvPolynomial * (2 * subringMvPolynomial * (subringMvPolynomial + subringMvPolynomial ^ 4)) = 2 * subringMvPolynomial ^ 3 + 2 * subringMvPolynomial ^ 6 := by ring
    rw [hBBound_6] at h1 ⊢
    linarith only [h1, e, hPowBound_77 3 (by norm_num), pow_nonneg hSPos.le 6]
  have hUnivIdentity_8 := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n τ E V →
      dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => hlab v)
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) hx hUnivIdentity_8) hInjectiveGt) hmkImpl
  have hZModEqBy_3 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.cardEqFinrank]
    push_cast
    linarith only [hcard]
  have hred : ω.EvalGtNcardCondition (realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.polynomialIdentity P x) (w.polynomialIdentity P (κ • F.shiftByNegFirstMoment)) ≤ e₁ + e + 2 * matrixInProof_20 * T / k + 1 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hallImpl le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, distPolynomialIdentity⟩, hcP⟩, hMStrictBound_2⟩
    have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
    have h7 := ω.naturalInProof P hP
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    obtain ⟨E', hLab_4, hLab_3⟩ := NodupFlatMapNodupSingletonTheory.zModEqDerivation w P errInProof_14 h7 j lab b hb heq V E hE u hInrDistinct hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := NodupFlatMapNodupSingletonTheory.mvPolynomialEqSupport w errInProof_14 n a
    have hInjectiveEqAlgebraMap : Function.Injective fun v => ((cN v : ℤ) : AlgebraicClosureZMod P) := by
      intro v v' h
      apply hcP.1
      apply (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective
      simpa [map_intCast] using h
    set aEqZero_2 : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => (((cN v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hToListEqSublist
    have hInjectiveEqOnePoint_2 : Function.Injective aEqZero_2 := fun v v' h => hInjectiveEqAlgebraMap (OnePoint.coe_injective h)
    set z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, aEqZero_2 v = t then w.polynomialIdentity P (D.z h.choose) else 0 with hSubmoduleMatrixIdentity_3
    have complexInProof_12 : ∀ v, z' (aEqZero_2 v) = w.polynomialIdentity P (D.z v) := by
      intro v
      have hex : ∃ v', aEqZero_2 v' = aEqZero_2 v := ⟨v, rfl⟩
      simp only [hSubmoduleMatrixIdentity_3, dif_pos hex]
      rw [hInjectiveEqOnePoint_2 hex.choose_spec]
    have hz' : ∀ v, z' (aEqZero_2 v) = w.resInProof (w.pairNode P errInProof_14) (isAlgebraicIff (nd v)) := by
      intro v
      rw [complexInProof_12, hZcLeLog_2, w.polynomialIdentityIffValuation errInProof_14]
    have hQ1Impl : Pairwise fun v v' => (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0) ≠ 0 := by
      intro v v' hvv h
      have e : existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(hNormLeX v).1, (hNormLeX v').2.1, (hNormLeX v).2.1, (hNormLeX v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply hvv
      apply hInjectiveEqAlgebraMap
      have h' : ((cN v : ℤ) : AlgebraicClosureZMod P) - ((cN v' : ℤ) : AlgebraicClosureZMod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have hQ2Impl : ∀ v, (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v 0 0 * (a, (1 : 𝓞 L)).1 + existsIsUnitFactorial v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : existsIsUnitFactorial v 0 0 * (a, (1 : 𝓞 L)).1 + existsIsUnitFactorial v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(hNormLeX v).1, (hNormLeX v).2.1]
        ring
      rw [e] at h
      have h0 : w.fractionRingAlgebraMap P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.iffNeZeroPowNeZero errInProof_14 _).1 h
      rw [map_sub, w.zModIdentity_29 errInProof_14] at h0
      exact hcP.2 v (sub_eq_zero.1 h0)
    have hMvPolynomialIdentity_36 : ∀ v, quantitativeInProof_3 (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (aEqZero_2 v)) = 0 := by
      intro v
      exact NodupFlatMapNodupSingletonTheory.matrixEqZero_45 _ (cN v)
    have hs' : (BinaryForms.homogeneousCoords ((((s : ℤ) : AlgebraicClosureZMod P)) : OnePoint (AlgebraicClosureZMod P))).1 * w.ι P errInProof_14 (a, (1 : 𝓞 L)).2 =
        (BinaryForms.homogeneousCoords ((((s : ℤ) : AlgebraicClosureZMod P)) : OnePoint (AlgebraicClosureZMod P))).2 * w.ι P errInProof_14 (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : AlgebraicClosureZMod P) * w.ι P errInProof_14 1 = 1 * w.ι P errInProof_14 a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have polynomialPadicAlgCl_2 := hEvalGoodReduction_2 (w.pairNode P errInProof_14) hQ1Impl hQ2Impl aEqZero_2 hMvPolynomialIdentity_36 z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image aEqZero_2, BinaryForms.IsIntegerStepWithin (z' t) recInl := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [complexInProof_12]
      exact w.supportMonomialPolynomialIdentity errInProof_14 ((D.int v).mono (hRecInlEqLeSup v))
    have hfz : arithmeticAllDegreesForm_2 aEqZero_2 z' recInl ((((s : ℤ) : AlgebraicClosureZMod P)) : OnePoint (AlgebraicClosureZMod P)) =
        hZImpl (P : ℕ) cN (fun v => w.polynomialIdentity P (D.z v)) s := by
      unfold arithmeticAllDegreesForm_2
      rw [← rangeConditionDataEq (P : ℕ) _ z' _ hint']
      unfold hZImpl
      rfl
    have hDistBound_13 : dist (w.polynomialIdentity P F) (hZImpl (P : ℕ) cN (fun v => w.polynomialIdentity P (D.z v)) s) ^ 2 ≤
        4 * k * recInl * evalInProof_2 (w.pairNode P errInProof_14) := by
      rw [w.polynomialIdentityIffValuation errInProof_14, ← hfz]
      exact polynomialPadicAlgCl_2
    have hxs : dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← hLab_3]
      exact hxP E' hLab_4
    have hpr := distLeMatrix_11 w P errInProof_14 h7 hT (hn P hP) j lab hZModEqBy_3 b hb hOneLeMatrix hMatrixBound_2
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (realInProof_4 P hP)⟩) hint hk hMatrixBound
      E (by convert hE.1) cN hcP.1 (fun v => D.z v) (fun v => distPolynomialIdentity v (Finset.mem_univ v) E hE) s x hxs
    have hd1Impl : dist (w.polynomialIdentity P F) (hZImpl (P : ℕ) cN (fun v => w.polynomialIdentity P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14) ≤ 1 / 2 := by
        have h1 := mul_le_mul hHouse_23 (hMStrictBound_2 errInProof_14).le (hEvalGoodReduction _) hSPos.le
        have e2 : 4 * (k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14) = 4 * ((k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14)) := by ring
        linarith only [h1, hSK, e2]
      exact NodupFlatMapNodupSingletonTheory.dLeOne hDistBound_13 h4 dist_nonneg
    have hDistIdentity_6 : dist (w.polynomialIdentity P F) (w.polynomialIdentity P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * matrixInProof_20 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hd1Impl hpr)
    have hResIdentity_2 : totalRank ((w.A.res P).M.Sub Unit) = 1 := by simpa using subEqCard_3 (ρ := Unit) (w.A.res P).mass
    have hEmptyVal_2 : ((k : ℝ≥0) • x).shiftByNegFirstMoment = (k : ℝ≥0) • x := by
      unfold L2Filtration.shiftByNegFirstMoment
      rw [L2Filtration.mulIdentity_2, hx₀, mul_zero, neg_zero, L2Filtration.natAbsEqX]
    have hc1 : dist (w.polynomialIdentity P ((k : ℝ≥0) • x)) (w.polynomialIdentity P F).shiftByNegFirstMoment ≤ 1 + (k * e₁ + 2 * matrixInProof_20 * T + k * e) := by
      rw [← hEmptyVal_2, w.polynomialIdentityIdentity_7]
      exact (L2Filtration.distBound_2 hResIdentity_2 _ _).trans (by rw [dist_comm]; exact hDistIdentity_6)
    have hxk : w.polynomialIdentity P x = κ • w.polynomialIdentity P ((k : ℝ≥0) • x) := by
      rw [w.polynomialIdentityEqResidue, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast hk0Impl.ne'), one_smul]
    rw [w.polynomialIdentityEqResidue, w.polynomialIdentityIdentity_7, hxk, RadialMetricAction.distIdentity, hNNRealIdentity_3]
    have hCurIdentity : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1Impl
    calc (k : ℝ)⁻¹ * dist (w.polynomialIdentity P ((k : ℝ≥0) • x)) (w.polynomialIdentity P F).shiftByNegFirstMoment
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * matrixInProof_20 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * matrixInProof_20 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * matrixInProof_20 * T / k + 1 := by linarith only [hCurIdentity]
  have hLeTransIdentity_48 : 0 ≤ realInProof_108 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hInjectiveGt
  have hPowEqPowLeOfLeOne : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, hLeTransIdentity_48, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hPowEqPowLeOfLeOne, hε0, hValueEqZero_15]
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists (ω := ω) (hlab ⟨0, hk0Impl⟩) hlt
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hIndepIdentity_3 : (Fintype.card w.D : ℝ) * (B + 2 * subringMvPolynomial ^ 4 + w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine NodupFlatMapNodupSingletonTheory.expLePow hLe_79 hValueNonneg_27 ?_
    have e : w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4)) = w.algebraMapInProof * (8 * subringMvPolynomial ^ 2) := by field_simp; ring
    have h8Impl : w.algebraMapInProof * (8 * subringMvPolynomial ^ 2) ≤ subringMvPolynomial * (8 * subringMvPolynomial ^ 2) := mul_le_mul_of_nonneg_right hCBound_6 (by positivity)
    have hinImpl : B + 2 * subringMvPolynomial ^ 4 + w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4)) ≤ 11 * subringMvPolynomial ^ 4 := by
      have e3Impl : subringMvPolynomial * (8 * subringMvPolynomial ^ 2) = 8 * subringMvPolynomial ^ 3 := by ring
      have ltTransPolynomialIdentityLt : subringMvPolynomial ^ 3 ≤ subringMvPolynomial ^ 4 := pow_le_pow_right₀ (by linarith only [hLe_79]) (by norm_num)
      linarith only [e, h8Impl, e3Impl, ltTransPolynomialIdentityLt, hEmptyVal_3, mvPolynomialInProof_11]
    have h1 := mul_le_mul_of_nonneg_left hinImpl hDNonneg
    have h2 : (Fintype.card w.D : ℝ) * (11 * subringMvPolynomial ^ 4) ≤ subringMvPolynomial * (11 * subringMvPolynomial ^ 4) :=
      mul_le_mul_of_nonneg_right hDBound_3 (by positivity)
    have e5 : subringMvPolynomial * (11 * subringMvPolynomial ^ 4) = 11 * subringMvPolynomial ^ 5 := by ring
    linarith only [h1, h2, e5, hPowBound_77 5 (by norm_num), pow_nonneg hSPos.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * subringMvPolynomial ^ 4 + w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hIndepIdentity_3, hPowEqPowLeOfLeOne, hε]
  have hfin := w.distLeSqrt (S := subringMvPolynomial) (K := K) (δ := 1 / 4) hxA hIsIntegralEqIsIntegralAlgHomIff (by norm_num)
    (by linarith only [hRS, hR0Impl]) (by linarith only [hRS, recInl_5]) hCoefficientNormEqMulPos ω hω hred hε'
  have hsq1 : Real.sqrt (8 * subringMvPolynomial * K) = 1 := by
    have e : 8 * subringMvPolynomial * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [hsq1] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
