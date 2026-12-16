module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.DistLeMatrix
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

private theorem mulBoundInProof_60 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hClosedBallMembership : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have hMvPolynomialEqTotalDegreeX : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem powBoundInProof_564 {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (hMulNonneg : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 hMulNonneg 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem lamBound_14 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem dLeOne {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem distLeMatrix_10 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, MeasurableCondition n (b α)) (hOneLeMatrix : 1 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8) (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (logNumberField_4 : Real.log (1 + |(u : ℝ)|) ≤ T)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : BinaryForms.Data w.A.M k) (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : MixedSampleSpace → ℤ} {τ₀ τ' realInProof_108 : ℝ} (locInl : Loc V₀)
    (hInrDistinct : eventProbability (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.firstMoment = 0) (hxA : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx : ω.EvalGtNcardCondition realInProof_108 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      SubmoduleCondition_2 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.reduceFiltration P x) (w.lNeCard P n b E') ≤ e)
    (hε : realInProof_108 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment) x ≤ 3 * (e₁ + e) + 2 * matrixInProof_20 * T / k + 10 := by
  classical
  have hk0Impl : 0 < k := by omega
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk0Impl
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.valueNonneg_4 (hfin ⟨0, hk0Impl⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hR0Impl : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk0Impl⟩)
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  set existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with hgzImpl
  set recInl : ℕ := Finset.univ.sup D.R with idealAbsNorm_16
  have hRecInlEqLeSup : ∀ v, D.R v ≤ recInl := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have hInjectiveEqOnePoint : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set isAlgebraicIff : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with onePoint_37
  have hZcLeLog_2 : ∀ v, isAlgebraicIff (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [onePoint_37, dif_pos hex]
    rw [hInjectiveEqOnePoint hex.choose_spec]
  have hOnePointEqGam : D.saturatedFiltration.fiber ((u : ℚ), 1) = arithmeticAllDegreesForm_2 nd isAlgebraicIff recInl ((u : ℚ) : OnePoint ℚ) := by
    unfold arithmeticAllDegreesForm_2
    rw [rangeConditionSubsetRflGt D (Finset.univ.image nd) isAlgebraicIff recInl nd (by simp) (fun v => by simp [BinaryForms.Data.natDegreeNeEval, hg, zMod_9, hnd, BinaryForms.homogeneousCoords])
      (fun v => (hZcLeLog_2 v).symm) hRecInlEqLeSup]
    rfl
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := by
    intro v
    simp [hgzImpl, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := by
    intro v v' hvv
    simp only [hgzImpl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hvv (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with hHn
  have hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn := by
    intro v
    unfold maxEntryNatAbs
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [hgzImpl, hHn] <;> omega
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * u + existsIsUnitFactorial v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [hgzImpl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have hAlgebraMapIdentity_34 : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [mvPolynomialInProof_32, hgzImpl, hnd, BinaryForms.homogeneousCoords]
  have hEmptyVal : ∀ v, w.A.IsFiniteStepGenerated (isAlgebraicIff (nd v)) := fun v => by rw [hZcLeLog_2]; exact hfin v
  have hIntIdentity : ∀ v, BinaryForms.IsIntegerStepWithin (isAlgebraicIff (nd v)) recInl := fun v => by rw [hZcLeLog_2]; exact (D.int v).mono (hRecInlEqLeSup v)
  obtain ⟨hFf, hLinearIndependentGt, monicInProof_34, evalInProof_2, hEvalGoodReduction, hEvalEvalBound, hEvalGoodReduction_2⟩ := evalBoundInProof_5 w.bGt existsIsUnitFactorial hdetImpl hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal hIntIdentity ((u : ℚ) : OnePoint ℚ) (by simp [BinaryForms.homogeneousCoords])
  have hcomapEq := logBound_71 w.bGt existsIsUnitFactorial hdetImpl hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd hAlgebraMapIdentity_34 isAlgebraicIff hEmptyVal hIntIdentity ((u : ℚ) : OnePoint ℚ) (by simp [BinaryForms.homogeneousCoords])
  set F := arithmeticAllDegreesForm_2 nd isAlgebraicIff recInl ((u : ℚ) : OnePoint ℚ) with hArgIdentity
  rw [hOnePointEqGam]
  have recInl_5 : (recInl : ℝ) ≤ R := by
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ D.R
    have e : (recInl : ℝ) = D.R v := by rw [idealAbsNorm_16, hvImpl]
    rw [e]
    exact hR v
  have hLogLeT_3 : Real.log Hn ≤ T := by
    obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [hHn, hvImpl]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact differentiableOnEqExp v
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    rw [hHn]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set subringMvPolynomial : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with hAddIdentity_10
  have hValueNonneg_27 : subringMvPolynomial ^ 10 ≤ ω.Λ := hΛ
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ recInl := Nat.cast_nonneg _
  obtain ⟨hLe_79, hlinImpl, hBS, realInProof_105, hAddNeZero_3⟩ : 300 ≤ subringMvPolynomial ∧ (k : ℝ) + T + R + B + 1 ≤ subringMvPolynomial ∧ (k : ℝ) * B ≤ subringMvPolynomial ∧
      (k : ℝ) * recInl ≤ subringMvPolynomial ∧ 2 * R + 1 ≤ subringMvPolynomial := lamBound_14 (by exact_mod_cast hk) hR0Impl hB0 hT recInl_5
  have hSPos : 0 < subringMvPolynomial := lt_of_lt_of_le (by norm_num) hLe_79
  have hSLeMul_2 : ∑ v, w.d.D (isAlgebraicIff (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (isAlgebraicIff (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hZcLeLog_2]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * recInl) ≤ subringMvPolynomial := by
    rcases Nat.eq_zero_or_pos recInl with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact hSPos.le
    · have hOneLeRecInl : (1 : ℝ) ≤ recInl := by exact_mod_cast hpos
      have realInProof_46 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hOneLeHn
      rw [Real.log_mul (mul_pos (mul_pos      two_pos realInProof_46) hValueEqZero_15).ne' (lt_of_lt_of_le one_pos hOneLeRecInl).ne',
        Real.log_mul (mul_pos two_pos         realInProof_46).ne' hValueEqZero_15.ne', Real.log_mul two_ne_zero realInProof_46.ne']
      have l2Impl : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have prodEqZero := Real.log_le_sub_one_of_pos hValueEqZero_15
      have mulMemToSubmodule := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeRecInl)
      linarith only [l2Impl, prodEqZero, mulMemToSubmodule, hLogLeT_3, recInl_5, hlinImpl, hB0]
  have hFinrankIdentity : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hmle : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) hmle).trans logNumberField_4
  have hsq : ((k : ℝ) * recInl) ^ 2 ≤ subringMvPolynomial ^ 2 := pow_le_pow_left₀ (mul_nonneg hValueEqZero_15.le hRecInlEqCastNonneg) realInProof_105 2
  have hDF : w.d.D F ≤ 2002 * subringMvPolynomial ^ 3 := by
    have h1 : ((k : ℝ) * recInl) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ subringMvPolynomial ^ 2 * subringMvPolynomial :=
      (mul_le_mul_of_nonneg_left hFinrankIdentity (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [hlinImpl, hk1Impl, hR0Impl, hB0]) hT0Impl (sq_nonneg _))
    have h2 : ((k : ℝ) * recInl) ^ 2 * Real.log (2 * Hn * k * recInl) ≤ subringMvPolynomial ^ 2 * subringMvPolynomial :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq hSPos.le)
    have h3 : subringMvPolynomial ≤ subringMvPolynomial ^ 3 := le_self_pow₀ (by linarith only [hLe_79]) (by norm_num)
    have e : subringMvPolynomial ^ 2 * subringMvPolynomial = subringMvPolynomial ^ 3 := by ring
    linarith only [hcomapEq, hSLeMul_2, hBS, h1, h2, h3, e]
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hSigmaIdentity : |F.firstMoment| ≤ k * recInl := (hLinearIndependentGt.filterLeB hm).2
  have hIR := IsRat.isMaximalIffAlgebraMap w.bGt hFf hLinearIndependentGt
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hNNRealIdentity_3 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hHxIdentity : IsRat w.d (κ • F.shiftByNegFirstMoment) (2 * recInl) (2002 * subringMvPolynomial ^ 3) := by
    have h : IsRat w.d (κ • F.shiftByNegFirstMoment) (κ * (k * recInl + |F.firstMoment|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [L2Filtration.mulIdentity_2, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.natAbsEqMul_2 κ 0 F.shiftByNegFirstMoment
      rw [L2Filtration.natAbsEqX] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [hNNRealIdentity_3, inv_mul_le_iff₀ hValueEqZero_15]
      linarith only [hSigmaIdentity]
    · rw [hNNRealIdentity_3]
      have hNeDistinct_2 : 0 ≤ w.d.D F := w.d.valueNonneg_4 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk1Impl) hNeDistinct_2
      linarith only [this, hDF]
  have hIsIntegralEqIsIntegralAlgHomIff : w.IsHomogeneousSubalgebraCondition (κ • F.shiftByNegFirstMoment) (2 * recInl) (2002 * subringMvPolynomial ^ 3) 0 := ⟨_, hHxIdentity, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * subringMvPolynomial) with hK
  have hCoefficientNormEqMulPos : 0 < K := by positivity
  have hmkImpl : ω.EvalGtNcardCondition (1 / 8) fun P => evalInProof_2 P < K := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) (TotalDegreeRegularCondition.mulGt (ω := ω) evalInProof_2 hEvalGoodReduction hCoefficientNormEqMulPos (hEvalEvalBound ω.S)) ?_
      (fun P _ h => h)
    exact mulBoundInProof_60 hLe_79 hValueNonneg_27 (powBoundInProof_564 (by linarith only [hLe_79]) hValueEqZero_15.le hRecInlEqCastNonneg realInProof_105 (hSLeMul_2.trans hBS) hL)
  have hUnivIdentity_8 := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => hlab v)
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := ω) hx hUnivIdentity_8) hInjectiveGt) hmkImpl
  have hred : ω.EvalGtNcardCondition (realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P (κ • F.shiftByNegFirstMoment)) ≤ e₁ + e + 2 * matrixInProof_20 * T / k + 1 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) hallImpl le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, distPolynomialIdentity⟩, hcP⟩, hMStrictBound_2⟩
    have h7 := ω.naturalInProof P hP
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    have submoduleSpanInProof_53 := submoduleConditionSubmoduleZMod hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) hInrDistinct
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := distLeMatrix_6 w P h7 hT (hn P hP) j hcard b hb hOneLeMatrix hMatrixBound_2
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (realInProof_4 P hP)⟩) hint hk hMatrixBound
      E hE.1 c hcP.1 (fun v => D.z v) (fun v => distPolynomialIdentity v (Finset.mem_univ v) E hE) u x (hxP _ submoduleSpanInProof_53)
    have hInjectiveEqAlgebraMap : Function.Injective fun v => (c v : AlgebraicClosureZMod P) := by
      intro a a' h
      apply hcP.1
      apply (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective
      simpa [map_intCast] using h
    set aEqZero_2 : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hToListEqSublist
    have hInjectiveEqOnePoint_2 : Function.Injective aEqZero_2 := fun a a' h => hInjectiveEqAlgebraMap (OnePoint.coe_injective h)
    set z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, aEqZero_2 v = s then w.A.reduceFiltration P (D.z h.choose) else 0 with hSubmoduleMatrixIdentity_3
    have hz' : ∀ v, z' (aEqZero_2 v) = w.A.reduceFiltration P (isAlgebraicIff (nd v)) := by
      intro v
      have hex : ∃ v', aEqZero_2 v' = aEqZero_2 v := ⟨v, rfl⟩
      simp only [hSubmoduleMatrixIdentity_3, dif_pos hex]
      rw [hInjectiveEqOnePoint_2 hex.choose_spec, hZcLeLog_2]
    have hPairwiseEqBy_3 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 := by
      intro v v' hvv hdvd
      have e : existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 = c v - c v' := by
        simp only [hgzImpl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply hvv
      apply hcP.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have hAddEqBy_35 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * ((u, 1) : ℤ × ℤ).1 + existsIsUnitFactorial v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : existsIsUnitFactorial v 0 0 * ((u, 1) : ℤ × ℤ).1 + existsIsUnitFactorial v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [hgzImpl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply hcP.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have hMvPolynomialIdentity_36 : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (aEqZero_2 v)) = 0 := by
      intro v
      simp [mvPolynomialInProof_32, hgzImpl, hToListEqSublist, BinaryForms.homogeneousCoords]
    have hDistBound_12 := hEvalGoodReduction_2 P hPairwiseEqBy_3 hAddEqBy_35 aEqZero_2 hMvPolynomialIdentity_36 z' hz' ((u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) (by simp [BinaryForms.homogeneousCoords])
    have hint' : ∀ s ∈ Finset.univ.image aEqZero_2, BinaryForms.IsIntegerStepWithin (z' s) recInl := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact ArithmeticGaussianGeometry.supportMonomialRes P (hIntIdentity v)
    have hfz : arithmeticAllDegreesForm_2 aEqZero_2 z' recInl ((u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
        hZImpl (P : ℕ) c (fun v => w.A.reduceFiltration P (D.z v)) u := by
      unfold arithmeticAllDegreesForm_2
      rw [← rangeConditionDataEq (P : ℕ) _ z' _ hint']
      unfold hZImpl
      rfl
    rw [hfz] at hDistBound_12
    have hd1Impl : dist (w.A.reduceFiltration P F) (hZImpl (P : ℕ) c (fun v => w.A.reduceFiltration P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * recInl * evalInProof_2 P ≤ 1 / 2 := by
        have h1 := mul_le_mul realInProof_105 hMStrictBound_2.le (hEvalGoodReduction P) hSPos.le
        have e : subringMvPolynomial * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * recInl * evalInProof_2 P = 4 * ((k : ℝ) * recInl * evalInProof_2 P) := by ring
        linarith only [h1, e, e2]
      exact dLeOne hDistBound_12 h4 dist_nonneg
    have hDistIdentity_6 : dist (w.A.reduceFiltration P F) (w.A.reduceFiltration P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * matrixInProof_20 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hd1Impl hpr)
    have hResIdentity_2 : totalRank ((w.A.res P).M.Sub Unit) = 1 := by simpa using subEqCard_3 (ρ := Unit) (w.A.res P).mass
    have hEmptyVal_2 : ((k : ℝ≥0) • x).shiftByNegFirstMoment = (k : ℝ≥0) • x := by
      unfold L2Filtration.shiftByNegFirstMoment
      rw [L2Filtration.mulIdentity_2, hx₀, mul_zero, neg_zero, L2Filtration.natAbsEqX]
    have hc1 : dist (w.A.reduceFiltration P ((k : ℝ≥0) • x)) (w.A.reduceFiltration P F).shiftByNegFirstMoment ≤ 1 + (k * e₁ + 2 * matrixInProof_20 * T + k * e) := by
      rw [← hEmptyVal_2, Lift.resIdentity_6]
      exact (L2Filtration.distBound_2 hResIdentity_2 _ _).trans (by rw [dist_comm]; exact hDistIdentity_6)
    have hxk : w.A.reduceFiltration P x = κ • w.A.reduceFiltration P ((k : ℝ≥0) • x) := by
      rw [ArithmeticGaussianGeometry.resIdentity, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast hk0Impl.ne'), one_smul]
    rw [ArithmeticGaussianGeometry.resIdentity, Lift.resIdentity_6, hxk, RadialMetricAction.distIdentity, hNNRealIdentity_3]
    have hCurIdentity : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1Impl
    calc (k : ℝ)⁻¹ * dist (w.A.reduceFiltration P ((k : ℝ≥0) • x)) (w.A.reduceFiltration P F).shiftByNegFirstMoment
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
  have hIndepIdentity_3 : (B + 2002 * subringMvPolynomial ^ 3 + 2000 * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine mulBoundInProof_60 hLe_79 hValueNonneg_27 ?_
    have hEmptyVal_3 : B ≤ subringMvPolynomial := by linarith only [hlinImpl, hk1Impl, hT, hR0Impl]
    have h1 : subringMvPolynomial ≤ subringMvPolynomial ^ 4 := le_self_pow₀ (by linarith only [hLe_79]) (by norm_num)
    have h2 : subringMvPolynomial ^ 2 ≤ subringMvPolynomial ^ 4 := pow_le_pow_right₀ (by linarith only [hLe_79]) (by norm_num)
    have h3 : subringMvPolynomial ^ 3 ≤ subringMvPolynomial ^ 4 := pow_le_pow_right₀ (by linarith only [hLe_79]) (by norm_num)
    have e : 2000 * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4)) = 16000 * subringMvPolynomial ^ 2 := by field_simp; ring
    have h4 : 0 ≤ subringMvPolynomial ^ 4 := by positivity
    rw [e]
    linarith only [hEmptyVal_3, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : realInProof_108 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * subringMvPolynomial ^ 3 + 2000 * subringMvPolynomial * (2 * subringMvPolynomial / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hIndepIdentity_3, hPowEqPowLeOfLeOne, hε]
  have hfin := w.distLeSqrt (S := subringMvPolynomial) (K := K) (δ := 1 / 4) hxA hIsIntegralEqIsIntegralAlgHomIff (by norm_num)
    (by linarith only [hlinImpl, hk1Impl, hT, hB0]) (by linarith only [hAddNeZero_3, recInl_5]) hCoefficientNormEqMulPos ω hred hε'
  have hsq1 : Real.sqrt (8 * subringMvPolynomial * K) = 1 := by
    have e : 8 * subringMvPolynomial * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [hsq1] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end ZeroFreeHalfPlane
