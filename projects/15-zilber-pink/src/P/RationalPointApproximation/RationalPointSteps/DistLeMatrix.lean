module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
import P.ResidueConePoints.ProfileSpans.DistLeMatrix
import P.RationalPointApproximation.RationalPointSteps.CastFin
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep
public import P.RationalPointApproximation.RationalPointSteps.PowBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem distLeMatrix_12 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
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
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : BinaryForms.Data w.W.M k) (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hD : ∀ v, w.heightImpl (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n τ E V → dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
        (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {realInProof_108 : ℝ} {x : w.W.M.F} (hx₀ : x.firstMoment = 0) (hxA : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx : ω.EvalGtNcardCondition realInProof_108 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n τ E' V →
      dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n (b ∘ Equiv.swap (none, lab) (some (.inr j), lab)) E') ≤ e)
    (hε : realInProof_108 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (1, 0)).shiftByNegFirstMoment) x ≤ 3 * (e₁ + e) + 2 * matrixInProof_20 * T / k + 10 := by
  classical
  have hPLiftIdentity : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have hk0Impl : 0 < k := by omega
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk0Impl
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.heightNonneg (hfin ⟨0, hk0Impl⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hR0Impl : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk0Impl⟩)
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hCardFrame : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hCardEqBy_18 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, hCardFrame, hD1]
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hD1.trans w.cardLeAlgebraMap
  have hcardImpl : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.cardEqFinrank]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => matrixInProof_31 (((cN v : ℤ)) : 𝓞 L) with hgzImpl
  set recInl : ℕ := Finset.univ.sup D.R with idealAbsNorm_16
  have hRecInlEqLeSup : ∀ v, D.R v ≤ recInl := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have hInjectiveEqOnePoint : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set isAlgebraicIff : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with onePoint_37
  have hZcLeLog_2 : ∀ v, isAlgebraicIff (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [onePoint_37, dif_pos hex]
    rw [hInjectiveEqOnePoint hex.choose_spec]
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := by
    intro v
    simp [hgzImpl, matrixInProof_31, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := by
    intro v v' hvv
    simp only [hgzImpl]
    rw [matrixEqSub]
    intro h
    apply hvv
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with hHn
  have hOneLeHn : 1 ≤ Hn := by omega
  have hAddEqBy_71 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [hHn]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((existsIsUnitFactorial v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (numberFieldLeAdd (cN v) i i').trans (hAddEqBy_71 v)
  have hHouse_2 : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact hHouse_2
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + existsIsUnitFactorial v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [hgzImpl, matrixInProof_31]
  have hAlgebraMapIdentity_34 : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [quantitativeInProof_3, hgzImpl, matrixInProof_31, hnd, BinaryForms.homogeneousCoords]
  have hEmptyVal : ∀ v, w.RangeStepCondition (isAlgebraicIff (nd v)) := fun v => by rw [hZcLeLog_2]; exact hfin v
  have hIntIdentity : ∀ v, BinaryForms.IsIntegerStepWithin (isAlgebraicIff (nd v)) recInl := fun v => by rw [hZcLeLog_2]; exact (D.int v).mono (hRecInlEqLeSup v)
  obtain ⟨hFf, hLinearIndependentGt, monicInProof_34, evalInProof_2, hEvalGoodReduction, hEvalEvalBound, hEvalGoodReduction_2⟩ := evalBoundInProof_5 w existsIsUnitFactorial hdetImpl hap hOneLeHn hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal hIntIdentity OnePoint.infty (by simp [BinaryForms.homogeneousCoords])
  have hcomapEq := logBound_71 w existsIsUnitFactorial hdetImpl hap hOneLeHn hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal hIntIdentity OnePoint.infty (by simp [BinaryForms.homogeneousCoords])
  set F := arithmeticAllDegreesForm_2 nd isAlgebraicIff recInl OnePoint.infty with hArgIdentity
  have hOnePointEqGam : D.saturatedFiltration.fiber (1, 0) = F := by
    rw [hArgIdentity]
    unfold arithmeticAllDegreesForm_2
    rw [rangeConditionSubsetRflGt D (Finset.univ.image nd) isAlgebraicIff recInl nd (by simp)
      (fun v => by rw [mvPolynomialIdentity_46 D (algebraMap (𝓞 L) L) (existsIsUnitFactorial := existsIsUnitFactorial) (fun v => hg v) v]; exact hAlgebraMapIdentity_34 v)
      (fun v => (hZcLeLog_2 v).symm) hRecInlEqLeSup]
    rfl
  rw [hOnePointEqGam]
  have recInl_5 : (recInl : ℝ) ≤ R := by
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ D.R
    have e : (recInl : ℝ) = D.R v := by rw [idealAbsNorm_16, hvImpl]
    rw [e]
    exact hR v
  have hLogLeT_3 : Real.log Hn ≤ T := by
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [hHn, hvImpl]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact differentiableOnEqExp v
  set subringMvPolynomial : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with hAddIdentity_10
  have hValueNonneg_27 : PLift (subringMvPolynomial ^ 10 ≤ ω.Λ) := hPLiftIdentity
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ recInl := Nat.cast_nonneg _
  obtain ⟨hLe_79, hlinImpl, hBS, realInProof_105, hAddNeZero_3⟩ : 300 ≤ subringMvPolynomial ∧ (k : ℝ) + T + R + B + 1 ≤ subringMvPolynomial ∧ (k : ℝ) * B ≤ subringMvPolynomial ∧
      (k : ℝ) * recInl ≤ subringMvPolynomial ∧ 2 * R + 1 ≤ subringMvPolynomial := addBound_221 (by exact_mod_cast hk) hR0Impl hB0 hT recInl_5
  clear_value subringMvPolynomial
  clear hAddIdentity_10
  have hSPos : 0 < subringMvPolynomial := lt_of_lt_of_le (by norm_num) hLe_79
  have hS1 : (1 : ℝ) ≤ subringMvPolynomial := by linarith only [hLe_79]
  have hTS : T ≤ subringMvPolynomial := by linarith only [hlinImpl, hk1Impl, hR0Impl, hB0]
  have hCBound_6 : w.algebraMapInProof ≤ subringMvPolynomial := hAlgebraMapLeT.trans hTS
  have hDBound_3 : (Fintype.card w.D : ℝ) ≤ subringMvPolynomial := hCardEqBy_18.trans hTS
  have hSLeMul_2 : ∑ v, w.heightImpl (isAlgebraicIff (nd v)) ≤ k * B := by
    calc ∑ v, w.heightImpl (isAlgebraicIff (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hZcLeLog_2]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have realInProof_46 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hHouse_2
  obtain ⟨hL, hL2⟩ := logBound_164 realInProof_46 hValueEqZero_15 hSPos hLogLeT_3 recInl_5 hlinImpl hB0 realInProof_105 hk1Impl hR0Impl
  have hFinrankIdentity : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * recInl) ^ 2 ≤ subringMvPolynomial ^ 2 := pow_le_pow_left₀ (mul_nonneg hValueEqZero_15.le hRecInlEqCastNonneg) realInProof_105 2
  have frameInProof_2 : subringMvPolynomial ≤ subringMvPolynomial ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.heightImpl F ≤ 4 * subringMvPolynomial ^ 4 := by
    have h1 : w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * recInl + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        subringMvPolynomial * subringMvPolynomial ^ 2 * (2 * subringMvPolynomial) := by
      rw [hFinrankIdentity, add_zero]
      have hLogNonneg : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * recInl + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [hHouse_2])
          (by linarith only [mul_nonneg hValueEqZero_15.le hRecInlEqCastNonneg]))
      have ha : w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 ≤ subringMvPolynomial * subringMvPolynomial ^ 2 :=
        mul_le_mul hCBound_6 hsq (sq_nonneg _) hSPos.le
      exact mul_le_mul ha hL2 hLogNonneg (by positivity)
    have e : subringMvPolynomial * subringMvPolynomial ^ 2 * (2 * subringMvPolynomial) = 2 * subringMvPolynomial ^ 4 := by ring
    have h4 : 0 ≤ subringMvPolynomial ^ 4 := by positivity
    have hF' := hcomapEq
    linarith only [hF', hSLeMul_2, hBS, h1, e, frameInProof_2, h4]
  have hMinEqMinLeRight : totalRank (w.W.M.Sub Unit) = 1 := by
    rw [FiniteMassSubmoduleSystem.matrixEqRange]
    exact w.W.mass
  have hSigmaIdentity : |F.firstMoment| ≤ k * recInl := (hLinearIndependentGt.filterLeB hMinEqMinLeRight).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hNNRealIdentity_3 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hHxIdentity : w.IsRat (κ • F.shiftByNegFirstMoment) (2 * recInl) (4 * subringMvPolynomial ^ 4) := by
    have h := (Ext.IsRat.isMaximalIffAlgebraMap hFf hLinearIndependentGt).smul κ
    refine h.mono ?_ ?_
    · rw [hNNRealIdentity_3, inv_mul_le_iff₀ hValueEqZero_15]
      linarith only [hSigmaIdentity]
    · rw [hNNRealIdentity_3]
      have hNeDistinct_2 : 0 ≤ w.heightImpl F := w.heightNonneg hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk1Impl) hNeDistinct_2
      linarith only [this, hDF]
  have hIsIntegralEqIsIntegralAlgHomIff : w.IsHomogeneousSubalgebraCondition (κ • F.shiftByNegFirstMoment) (2 * recInl) (4 * subringMvPolynomial ^ 4) 0 := ⟨_, hHxIdentity, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * subringMvPolynomial) with hK
  have hCoefficientNormEqMulPos : 0 < K := by positivity
  have hmk0 := w.cardGtPairNode hω evalInProof_2 hEvalGoodReduction hEvalEvalBound hCoefficientNormEqMulPos
  have hmkImpl : ω.EvalGtNcardCondition (1 / 8) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, evalInProof_2 (w.pairNode P hP) < K := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hmk0 ?_ (fun P _ h => h)
    refine mulBoundInProof_104 hLe_79 hValueNonneg_27.down ?_
    have hs0 : 0 ≤ ∑ v, w.heightImpl (isAlgebraicIff (nd v)) := Finset.sum_nonneg fun v _ => w.heightNonneg (hEmptyVal v)
    have hAlgebraMapNeZero : 0 ≤ w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 * Real.log (2 * Hn * k * recInl) := by
      rcases Nat.eq_zero_or_pos recInl with h0 | hpos
      · rw [h0]; simp
      · have hOneLeRecInl : (1 : ℝ) ≤ recInl := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [hOneLeC_2]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [hHouse_2]) hk1Impl) hOneLeRecInl
    have hX : 2 * (k : ℝ) * recInl * (∑ v, w.heightImpl (isAlgebraicIff (nd v)) + w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 *
        Real.log (2 * Hn * k * recInl)) ≤ 2 * subringMvPolynomial * (subringMvPolynomial + subringMvPolynomial ^ 4) :=
      powBoundInProof_254 hCBound_6 hsq hSPos hOneLeC_2 hL hSLeMul_2 hBS realInProof_105 hs0 hAlgebraMapNeZero
    have hPowEqPowLePowRight_93 : subringMvPolynomial ^ 3 ≤ subringMvPolynomial ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have hClosedBallMembership : 0 ≤ 2 * (k : ℝ) * recInl * (∑ v, w.heightImpl (isAlgebraicIff (nd v)) + w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 *
        Real.log (2 * Hn * k * recInl)) := by
      have := hEvalEvalBound ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * recInl * (∑ v, w.heightImpl (isAlgebraicIff (nd v)) + w.algebraMapInProof * ((k : ℝ) * recInl) ^ 2 *
          Real.log (2 * Hn * k * recInl))) ≤ subringMvPolynomial * (2 * subringMvPolynomial * (subringMvPolynomial + subringMvPolynomial ^ 4)) :=
          mul_le_mul hDBound_3 hX hClosedBallMembership hSPos.le
      _ = 2 * subringMvPolynomial ^ 3 + 2 * subringMvPolynomial ^ 6 := by ring
      _ ≤ 20000 * subringMvPolynomial ^ 6 := by linarith only [hPowEqPowLePowRight_93, pow_nonneg hSPos.le 6]
  have hUnivIdentity_8 := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n τ E V →
      dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
        (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => hlab v)
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) hx hUnivIdentity_8) hInjectiveGt) hmkImpl
  have hred : ω.EvalGtNcardCondition (realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.polynomialIdentity P x) (w.polynomialIdentity P (κ • F.shiftByNegFirstMoment)) ≤ e₁ + e + 2 * matrixInProof_20 * T / k + 1 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hallImpl le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, distPolynomialIdentity⟩, hcP⟩, hMStrictBound_2⟩
    have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
    have h7 := ω.naturalInProof P hP
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    have hSupport : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (realInProof_4 P hP)⟩
    have hDistPolynomialIdentity : ∀ v, dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
        (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => distPolynomialIdentity v (Finset.mem_univ v) E hE
    have hDistIdentity_9 : dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n (b ∘ Equiv.swap (none, lab) (some (.inr j), lab)) E) ≤ e :=
      hxP E hE
    have squarefreeInProof_10 : IsUniformLocal fun o i => E i o := by convert hE.1
    have hpr := HNcardDiteCondEqTrueTheory.distLeMatrix_4 w P errInProof_14 h7 hT (hn P hP) j lab hcardImpl b hb hOneLeMatrix hMatrixBound_2
      hSupport hint hk hMatrixBound E squarefreeInProof_10 cN hcP D.z hDistPolynomialIdentity x hDistIdentity_9
    have hMapIntCastIdentity : ∀ a : ℤ, w.ι P errInProof_14 (a : 𝓞 L) = (a : AlgebraicClosureZMod P) := fun a => map_intCast _ a
    have hInjectiveEqAlgebraMap : Function.Injective fun v => ((cN v : ℤ) : AlgebraicClosureZMod P) := by
      intro a a' h
      apply hcP
      apply (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective
      simpa [map_intCast] using h
    set aEqZero_2 : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => (((cN v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hToListEqSublist
    have hInjectiveEqOnePoint_2 : Function.Injective aEqZero_2 := fun a a' h => hInjectiveEqAlgebraMap (OnePoint.coe_injective h)
    set z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = s then w.polynomialIdentity P (D.z h.choose) else 0
      with hSubmoduleMatrixIdentity_3
    have hPolynomialIdentityIdentity_10 : ∀ v, z' (aEqZero_2 v) = w.polynomialIdentity P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = aEqZero_2 v := ⟨v, rfl⟩
      simp only [hSubmoduleMatrixIdentity_3, dif_pos hex]
      rw [hInjectiveEqOnePoint_2 hex.choose_spec]
    have hz' : ∀ v, z' (aEqZero_2 v) = w.resInProof (w.pairNode P errInProof_14) (isAlgebraicIff (nd v)) := by
      intro v
      rw [hPolynomialIdentityIdentity_10, hZcLeLog_2, w.polynomialIdentityIffValuation errInProof_14]
    have hQ1Impl : Pairwise fun v v' => (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0) ≠ 0 := by
      intro v v' hvv
      show w.ι P errInProof_14 (existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0) ≠ 0
      simp only [hgzImpl]
      rw [matrixEqSub, hMapIntCastIdentity]
      intro h
      apply hvv
      apply hInjectiveEqAlgebraMap
      have h2 : ((cN v : ℤ) : AlgebraicClosureZMod P) - ((cN v' : ℤ) : AlgebraicClosureZMod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have hQ2Impl : ∀ v, (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        existsIsUnitFactorial v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P errInProof_14 (existsIsUnitFactorial v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + existsIsUnitFactorial v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [hgzImpl, matrixInProof_31]
    have hMvPolynomialIdentity_36 : ∀ v, quantitativeInProof_3 (w.pairNode P errInProof_14).1.ι (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (aEqZero_2 v)) = 0 := by
      intro v
      have e0 : existsIsUnitFactorial v 0 0 = 1 := by simp [hgzImpl, matrixInProof_31]
      have e1 : existsIsUnitFactorial v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [hgzImpl, matrixInProof_31]
      show w.ι P errInProof_14 (existsIsUnitFactorial v 0 0) * ((cN v : ℤ) : AlgebraicClosureZMod P) + w.ι P errInProof_14 (existsIsUnitFactorial v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, hMapIntCastIdentity]
      ring
    have hDistBound_12 : dist (w.resInProof (w.pairNode P errInProof_14) F) (arithmeticAllDegreesForm_2 aEqZero_2 z' recInl OnePoint.infty) ^ 2 ≤
        4 * k * recInl * evalInProof_2 (w.pairNode P errInProof_14) :=
      hEvalGoodReduction_2 (w.pairNode P errInProof_14) hQ1Impl hQ2Impl aEqZero_2 hMvPolynomialIdentity_36 z' hz' OnePoint.infty
        (by show (BinaryForms.homogeneousCoords (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).1 * w.ι P errInProof_14 0 =
          (BinaryForms.homogeneousCoords (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).2 * w.ι P errInProof_14 1; simp [BinaryForms.homogeneousCoords])
    have hint' : ∀ s ∈ Finset.univ.image aEqZero_2, BinaryForms.IsIntegerStepWithin (z' s) recInl := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hPolynomialIdentityIdentity_10]
      exact w.supportMonomialPolynomialIdentity errInProof_14 ((D.int v).mono (hRecInlEqLeSup v))
    have hfz : arithmeticAllDegreesForm_2 aEqZero_2 z' recInl OnePoint.infty = frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) z' OnePoint.infty := by
      unfold arithmeticAllDegreesForm_2
      rw [← rangeConditionDataEq (P : ℕ) _ z' _ hint']
    have hd1Impl : dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image aEqZero_2) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14) ≤ 1 / 2 := by
        have h1 := mul_le_mul realInProof_105 (hMStrictBound_2 errInProof_14).le (hEvalGoodReduction (w.pairNode P errInProof_14)) hSPos.le
        have e : subringMvPolynomial * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14) = 4 * ((k : ℝ) * recInl * evalInProof_2 (w.pairNode P errInProof_14)) := by ring
        linarith only [h1, e, e2]
      have hFinrankEqFinrankPos := dLeOne_2 hDistBound_12 h4 dist_nonneg
      rw [w.polynomialIdentityIffValuation errInProof_14, ← hfz]
      exact hFinrankEqFinrankPos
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
  have hKerSubschemeIsoIdentity : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have hPowEqPowLeOfLeOne : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, hLeTransIdentity_48, hKerSubschemeIsoIdentity]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hPowEqPowLeOfLeOne, hε0, hValueEqZero_15]
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists (ω := ω) (hlab ⟨0, hk0Impl⟩) hlt
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : subringMvPolynomial * K = 1 / 8 := by rw [hK]; field_simp
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hIndepIdentity_3 : (Fintype.card w.D : ℝ) * (B + 4 * subringMvPolynomial ^ 4 + w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    powBoundInProof_330 hK hLe_79 hValueNonneg_27.down hCBound_6 hlinImpl hk1Impl hR0Impl hT0Impl hS1 frameInProof_2 hDNonneg hDBound_3 hSPos
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * subringMvPolynomial ^ 4 + w.algebraMapInProof * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hIndepIdentity_3, hε, hKerSubschemeIsoIdentity]
  have aevalInProof_80 := w.distLeSqrt (S := subringMvPolynomial) (K := K) (δ := 1 / 4) hxA hIsIntegralEqIsIntegralAlgHomIff (by norm_num)
    (by linarith only [hAddNeZero_3, hR0Impl]) (by linarith only [hAddNeZero_3, recInl_5, hR0Impl]) hCoefficientNormEqMulPos ω hω hred hε'
  have hsq1 : Real.sqrt (8 * subringMvPolynomial * K) = 1 := by
    have e : 8 * subringMvPolynomial * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [hsq1] at aevalInProof_80
  rw [dist_comm]
  linarith only [aevalInProof_80, he₁, he0]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
