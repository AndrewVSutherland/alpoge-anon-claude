import P.NumberFieldHouses.IntegralPointsAllDegrees.Factorial2
import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankFinrankPos2
import P.NumberFieldHouses.IntegralPointsAllDegrees.LogBound
import P.NumberFieldHouses.IntegralPointsAllDegrees.MNeArithmetic
import P.NumberFieldHouses.IntegralPointsAllDegrees.PolynomialEqCoeff

namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard AllDegreesForm
open Arithmetic.D.PhaseSurjectiveSurjectivePhaseData Arithmetic.D.PairFilterLogUpdateCommData Arithmetic.D.NumberFieldFinrankCondition_57

def polynomialNatDegree (a N : ℕ) : ℕ := (factorialInProof_39 a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem addLeFactorial_11 (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ polynomialNatDegree a N ∧
      factorialInProof_39 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ polynomialNatDegree a N := by
  set s := a + N + 2 with hs
  have hs2Impl : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have h8Impl : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left hs2Impl 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have dualCondition_5 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_12 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have absDiv : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : polynomialNatDegree a N = (factorialInProof_39 a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc factorialInProof_39 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ factorialInProof_39 a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (factorialInProof_39 a N 0 + 1) * (64 * s ^ 8) := by ring

theorem lamFinrank : NumberFieldSubringCondition_5 polynomialNatDegree := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := abcStatementLam G α β lam + cfInProof_2 F with hAlgebraMapEqEval
  set D := N * (a * (N - 1)) with denInProof_12
  have hd1Impl : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hH0 := lamNonneg_2 G α β lam
  have hfe := logBound_244 (F := F)
  have hLeTransIdentity_62 := oneBound_11 (F := F)
  have hX1 : 1 ≤ X := by linarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hLogEqBy : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, hc2Impl⟩ := addLeFactorial_11 a N
  set cr := factorialInProof_39 a N 0 with hcrImpl
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with hQEqAdd
  have hByIdentity_94 : (Q : ℝ) ≤ polynomialNatDegree a N := by exact_mod_cast hc1
  have hArithmeticIdentity_12 : (cr : ℝ) * Q + (D + 3) ≤ polynomialNatDegree a N := by exact_mod_cast hc2Impl
  have hCastNonnegIdentity_3 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hValueNonneg_23 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogEqLogNonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases ht0Impl : t = 0
  · left
    rw [ht0Impl, abcStatementEqZero_3]
    exact hValueNonneg_23
  have hMvPolynomialAlgebraMap := PhaseSurjectiveSurjectivePhaseData.finrankBoundDerivative hD.form
  have hValueNonneg_26 := finrankBoundNeZero hD
  obtain ⟨j, hjle, hqjImpl, hwjImpl⟩ := logBound_8 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (finrankBound G (derivative G))) (valueNeZero_80 hMvPolynomialAlgebraMap hValueNonneg_26)
  have hLtSuccIffIdentity_3 : j ≤ Module.finrank ℚ F + D := hjle.trans (Nat.add_le_add_left (natDegreeLeN_3 hMvPolynomialAlgebraMap) _)
  have hMvPolynomialDistinct_5 : MvPolynomial.eval ![-(j : F), 1] (finrankBound G (derivative G)) ≠ 0 := by
    rwa [evalEqMvPolynomial] at hqjImpl
  have hℓ := logBound_225 hd1Impl hLtSuccIffIdentity_3
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with contDiffAtInProof_19
  have hValueNonneg_25 : 0 ≤ ℓ := by positivity
  have hAddEqBy_80 : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwjImpl (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have hjtImpl : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ ht0Impl]; ring
    rw [e]
    exact mul_ne_zero ht0Impl hu0
  have hAddIdentity_43 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff ht0Impl, add_mul, inv_mul_cancel₀ ht0Impl],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := hwjImpl w
    rw [hAddIdentity_43, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have hFinrankIdentity : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [hAddIdentity_43, (Arithmetic.F.finrankFinrankPos_2 F (t⁻¹ + (j : F))).2.2.1]
    have h := abcStatementBound_6 (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (Arithmetic.F.finrankFinrankPos_2 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, polynomialEval_19, houseInProof_14, houseInProof_11, houseInProof_10⟩ := mNeArithmetic finrankFinrankPos_9 G α β lam
  have hB0 : 0 ≤ abcStatementLam G α β lam + 2 * cfInProof_2 F := by linarith
  obtain ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, hSubringIdentity_6, hSubMemIdeal, dataLam, hBaseMembership, hDb, hLogEqBy_14, hLogEqBy_3, hLogEqBy_24⟩ :=
    polynomialEqCoeff hD hm0 hB0 hValueNonneg_25 hml polynomialEval_19 houseInProof_14 houseInProof_11 houseInProof_10 j hℓ
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (abcStatementLam G α β lam + 2 * cfInProof_2 F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← hMdefImpl] at hBaseMembership hDb hLogEqBy_14 hLogEqBy_3 hLogEqBy_24
  have extInProof_17 : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (abcStatementLam G α β lam + 2 * cfInProof_2 F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (abcStatementLam G α β lam + 2 * cfInProof_2 F) + ℓ) := hMdefImpl
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have hM0Impl : 0 ≤ M := by rw [hMdefImpl]; positivity
  have hQLeX : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hByIdentity_94) hClosedBallMembership
    rw [hQEqAdd]
    push_cast
    linarith
  have hMBound_11 : M ≤ Λ := extInProof_17.trans hQLeX
  have isHomogeneousGt : (m : F) ≠ 0 := by exact_mod_cast hm0
  have hValueNeZero_15 : finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) =
      subringInProof_72 (m : F) (j : F) (finrankBound G (derivative G)) := by
    rw [hSubringIdentity_6]
    exact finrankBoundEqSubring hD.form.monic _ _
  have h01Impl : MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
    exact mul_ne_zero (pow_ne_zero _ isHomogeneousGt) hMvPolynomialDistinct_5
  have hvImpl : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hMvPolynomialIdentity_38 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, hvImpl, mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
  have hptImpl : (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hSubringIdentity_6, subringEqEval hD.form (m : F) (j : F) s t hjtImpl, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) = 0 := by
      rw [hMvPolynomialIdentity_38, hz, mul_zero]
    have oneLeExpExp := abcStatementLeLog_4 factorialInProof_64 rfl hSubMemIdeal (L := M + N) (by linarith)
      (fun i e => (hBaseMembership i e).trans (by linarith)) hDb h01Impl hz' hw'
    have hSymIdentity : (factorialInProof_39 a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [hSymIdentity] at oneLeExpExp
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [hQEqAdd]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right inlInr hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL hCastNonnegIdentity_3
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right hArithmeticIdentity_12 hClosedBallMembership
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := hValueNonneg_23, form := hSubMemIdeal, size := fun i e => (hBaseMembership i e).trans hMBound_11, lead := h01Impl, data := dataLam,
        small := ⟨hLogEqBy_14.trans hMBound_11, hLogEqBy_3.trans hMBound_11, fun e => (hLogEqBy_24 e).trans hMBound_11⟩ }, ?_, hptImpl, ?_, hw'⟩
    · rw [hMvPolynomialIdentity_38]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isHomogeneousGt hjtImpl)) hz
    · have hMulIdentity_138 : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ polynomialNatDegree a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  hClosedBallMembership
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end Arithmetic.IntegralPoints.AllDegrees
