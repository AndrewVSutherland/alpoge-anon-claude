import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.IntegralPointsAllDegrees.AddBound

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard Arithmetic.D.NumberFieldDenMvPolynomialCofData

private lemma addBound_739 (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ arithmeticAbelianHeights_9 a N := by
  have h : 64 * (a + N + 2) ≤ arithmeticAbelianHeights_9 a N := by
    unfold arithmeticAbelianHeights_9
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma addLeLog_31 {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hForm_2 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have isAlgebraicInProof_149 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right hForm_2 (by linarith)
  have hMulEqLtOfLtOfLe : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have singleIdentityIdentity : K * (Λ + E) = K * Λ + K * E := by ring
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have s3Impl : (N : ℝ) ≤ a * N := le_mul_of_one_le_left inlInr ha'
  have s4Impl : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have cardGt : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem existsNontrivialNotNontrivialIff : NumberFieldMvPolynomialCondition arithmeticAbelianHeights_9 := by
  intro a N F _ _ G s t Λ ha hN hG h1t hptImpl ht2Impl
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := xNeInfinitePlace t ht2Impl
  obtain ⟨m₀, u₁, lamSubmodule, hm0, hrel, hmuImpl⟩ := lamSubmoduleDistinct x z hx0 hI
  have listHeightLog : 0 ≤ AbcStatement.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have hE1 : 1 ≤ cfInProof_2 F := oneBound_11
  obtain ⟨hLogLeLx, hNormStrictBound, hlm, hLam_19, hLam_26⟩ := lamSubmoduleBound_2 t ht2Impl unfoldFinrankLe listHeightLog hE1 finrankExpLeExp
    x z m₀ u₁ lamSubmodule hz hxw hmuImpl hrel
  have hM : (1 : ℝ) ≤ Real.exp (AbcStatement.ht t + 2 * cfInProof_2 F + 1) := Real.one_le_exp (by linarith)
  have hAevalEqRange : house (x : F) ≤ Real.exp (AbcStatement.ht t + 2 * cfInProof_2 F + 1) :=
    (houseLeExp x).trans (Real.exp_le_exp.2 (by linarith))
  have hzMImpl : house (z : F) ≤ Real.exp (AbcStatement.ht t + 2 * cfInProof_2 F + 1) :=
    (houseLeExp z).trans (Real.exp_le_exp.2 hNormStrictBound)
  obtain ⟨y, -, hy0, hyh⟩ := evalIdentity_90 hG.form (by omega) hG.size hptImpl x z hz hM hAevalEqRange hzMImpl
  have hLogBound_51 := addBound_403 y hG.nonneg (by linarith) hyh
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := addLeLog_31 (h := AbcStatement.ht t) ha hG.nonneg hE1 (addBound_739 a N)
  have coreInProof : a * N ≤ primeWittVector_2 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (algebraMapNeZero a N)]
  have hk2Impl : 2 ≤ primeWittVector_2 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, lamSubmodule], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(mvPolynomialLeMul ha hG.form).trans coreInProof,
        fun m => (mvPolynomialLeAdd_6 hG.form hG.nonneg hG.size m).trans k2Impl, ?_⟩
      show MvPolynomial.eval _ (mvPolynomialInProof_143 G) = 0
      rw [mvPolynomialEqEval_7]
      exact hy0
    · refine ⟨?_, fun m => (mvPolynomialLeAdd_4 m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show varLocalHeight x ≤ 1 * _
      linarith
    · show varLocalHeight y ≤ (a : ℝ) * _
      linarith
    · show varLocalHeight z ≤ 1 * _
      linarith
    · show varLocalHeight u₁ ≤ 1 * _
      linarith
    · show varLocalHeight lamSubmodule ≤ 1 * _
      linarith
  · show _ ≤ normFinrank x
    linarith
  · have hΔ := mvPolynomialNeZero_12 (subringInProof_74 hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end Arithmetic.AllDegreesForm
