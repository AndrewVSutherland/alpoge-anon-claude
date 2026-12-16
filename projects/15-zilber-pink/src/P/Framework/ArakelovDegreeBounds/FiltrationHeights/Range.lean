module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub BinaryForms ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev renameLeAdd (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := linearMulMatrix 1 0 e

theorem matrixIdentity_388 (e : ℕ) : intMatrixCast ℚ (renameLeAdd e) = linearMulMatrix 1 0 e := by
  ext
  simp [intMatrixCast, renameLeAdd, linearMulMatrix, apply_ite]

theorem addEqOne_15 (e : ℕ) : matrixInProof_76 ℤ (Fin.succ : Fin e → Fin (e + 1)) * renameLeAdd e = 1 := by
  ext
  simp [matrixEqSubmatrix, renameLeAdd, linearMulMatrix, Matrix.one_apply, Fin.ext_iff]

theorem addEqEvalDistinct_2 (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    restrictedKernel (ev 0 (e + 1)) (E.sections (e + 1)) = rationalImage (renameLeAdd e) (E.sections e) := by
  have hoff : E.subalgebraMvPolynomial (0, -1) := ⟨by simp, fun v => by simpa [BinaryForms.Data.natDegreeNeEval] using h₀.2 v⟩
  have hbot := BinaryForms.submoduleSystemSub_2 (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [restrictedKernel, rationalImage, matrixIdentity_116, Int.cast_zero, hbot, matrixIdentity_388]
  rw [← BinaryForms.Data.comapSubmoduleIdentity_5 (D := E.toData) hoff e, SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]

theorem degBoundInProof_5 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) :
    d.deg (rationalImage (renameLeAdd e) S) ≤ d.deg S + 2 * lamBinEntropy (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixInProof_76 ℤ Fin.succ
  have hT : A.IsStepGenerated (rationalImage (renameLeAdd e) S) := subInProof_16 _ hS
  have hback : rationalImage p (rationalImage (renameLeAdd e) S) = S := by
    rw [rationalImage, rationalImage, SubmoduleSystem.Sub.hIdentity, mulEqOne_56 ℚ (addEqOne_15 e), SubmoduleSystem.Sub.matrixEqS]
  have hnorm : StepLogCondition_2 (intMatrixCast ℚ p) 1 := fun i j => by
    simp [intMatrixCast, p, matrixInProof_76]
    split_ifs <;> simp
  have hvImpl := d.logCardLe hT one_pos hnorm
  rw [d.integralIdentityIdentity_4 hT] at hvImpl
  simp [ArakelovDegree.integralMapDegreeDefect, hback, show e + 1 + e = 2 * e + 1 by ring] at hvImpl
  have hUnfoldIdentity : 0 ≤ A.globalImageDefect p (rationalImage (renameLeAdd e) S) := by simp [primesENNRealIdentity (d.summable _ _ hT)]
  linarith [d.nonpos _ (subSubmoduleSystem p hT)]

theorem integralIdentityLeAdd {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) : d.integralMapDegreeDefect S (ev 0 e) ≤ 2 * lamBinEntropy (e + 1) := by
  have hnorm : StepLogCondition_2 (intMatrixCast ℚ (ev 0 e)) 1 := fun k i => by
    simp [intMatrixCast, depIdentity_2, abs_pow, pow_le_one₀]
  simpa [d.integralIdentityIdentity_4 hS] using d.logCardLe hS one_pos hnorm

theorem addLeDeg (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) : A.globalImageDefect (ev 0 (e + 1)) (E.sections (e + 1)) ≤
    d.deg (E.sections e) - d.deg (E.sections (e + 1)) + 4 * lamBinEntropy (2 * e + 2) := by
  have hW := finInProof E.toData E.fin
  have hkerImpl := addEqEvalDistinct_2 E h₀ e ▸ degBoundInProof_5 d (hW e)
  have hvImpl := integralIdentityLeAdd d (hW (e + 1))
  unfold ArakelovDegree.integralMapDegreeDefect at hvImpl
  linarith [d.nonpos _ (subInProof_16 (intMatrixCast ℚ (ev 0 (e + 1))) (hW (e + 1))),
    monotoneInProof_4 (show e + 1 + 1 ≤ 2 * e + 2 by omega), monotoneInProof_4 (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [BinaryForms.Data.sumR, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.existsIsUnitFactorial v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem logBound_9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEntropy (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have expInProof_149 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have toIntegerInProof : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le expInProof_149 hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) expInProof_149,
      mul_le_mul h h zero_le_one (by positivity)]
  have differentiableOnEqExp := Real.log_le_log (by positivity) toIntegerInProof
  simp only [lamBinEntropy, Real.log_pow] at differentiableOnEqExp ⊢
  push_cast at differentiableOnEqExp ⊢
  nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def rangeInProof_2 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.sumR), A.localImageDefect ℓ (ev 0 (e + 1)) (E.sections (e + 1))

theorem rangeNonneg_2 (ℓ : Nat.Primes) : 0 ≤ rangeInProof_2 E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [toRealIdentity]

theorem rangeLeDeg (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeInProof_2 E ℓ * Real.log ℓ ≤ -d.deg (E.sections (2 * E.sumR)) + 2 * E.sumR * (4 * lamBinEntropy (4 * E.sumR)) := by
  have hW := finInProof E.toData E.fin
  simp only [rangeInProof_2, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.sections e) - d.deg (E.sections (e + 1)) + 4 * lamBinEntropy (4 * E.sumR)) fun e he => ?_).trans ?_
  · have h := addLeDeg d E h₀ e
    unfold ArithmeticGaussianGeometry.globalImageDefect at h
    linarith [(summableGtLog (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [toRealIdentity]),
      monotoneInProof_4 (show 2 * e + 2 ≤ 4 * E.sumR by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.sections e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem rangeLeLog {C₀ C : ℝ} (hC₀ : d.LogDegCondition C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeInProof_2 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · simp [rangeInProof_2, hR, Finset.sum_nonneg fun v _ => d.valueNonneg_4 (E.fin v)]
  have hH := oneBound_4 E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by norm_cast; nlinarith)
  have hlowImpl := (hC₀ E (2 * E.sumR) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at hlowImpl
  nlinarith [rangeLeDeg d E h₀ s, logBound_9 hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ)) hL)]

end ArithmeticProofFramework.PadicValIntPureTheory
