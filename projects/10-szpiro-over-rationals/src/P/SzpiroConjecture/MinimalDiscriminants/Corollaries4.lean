module
public import P.SzpiroConjecture.MinimalDiscriminants.CorollariesCondition
public import P.SzpiroConjecture.LSeriesBounds.Corollaries2
public import P.SzpiroConjecture.ModularParametrization.IcoIciOneBound
public import P.SzpiroConjecture.ModularParametrization.Empty

@[expose] public section

namespace Corollaries

open AbcStatement Real CongruenceSubgroup

private lemma sizeRootBound {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : sizeRoot ε K T ≤ sizeRoot ε K N := by
  unfold sizeRoot
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma sizeRootNonneg_2 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ sizeRoot ε K T := by
  unfold sizeRoot
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma logBound_168 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (hadmImpl : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * sizeRoot ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hMulLeMulOfNonnegLeftIdentity_14 : (T : ℝ) ≤ N := by exact_mod_cast hadmImpl
  have differentiableOnEqExp : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) hMulLeMulOfNonnegLeftIdentity_14
  have hLogBound_37 : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := sizeRootBound hε hε' hK hMulLeMulOfNonnegLeftIdentity_14
  have hs0 := sizeRootNonneg_2 (ε := ε) hK T
  gcongr

theorem corollariesInProof_276 : CorollariesCondition_451 := by
  intro initInProof_2 hCoeffInProof_14 rpowNonneg_12 ε K hε hε' hK naturalInequalityAt_7 W hΔ hminImpl N hN
  obtain ⟨L, M, f, c, D, hW, hLogLePow_14, hc, hP, hD, hDle⟩ :=
    corollariesInProof_328 rpowNonneg_12 ε K hε hε' hK naturalInequalityAt_7 W hΔ hminImpl
  obtain ⟨hN1, hadmImpl⟩ := initInProof_2 W hΔ hminImpl
  have cardInProof_125 := hCoeffInProof_14 W hΔ hminImpl
  rw [← hN] at hN1 hadmImpl cardInProof_125
  have hE : PrimeCardZModCondition W (W.baseChange ℚ).LFunction := baseChangeLFunction W hΔ hminImpl
  have symplecticGroupInProof_18 : corollariesInProof_3 W ∣ M := corollariesPrime W M f _ hΔ hE hW.2.2.2.2
  have coefficientNormInProof : 1 ≤ corollariesInProof_3 W := Nat.pos_of_dvd_of_pos hadmImpl hN1
  exact ⟨L, M, f, c, D, hW, hLogLePow_14.trans (mul_dvd_mul_left 1728 hadmImpl),
    cardInProof_125.trans (mul_dvd_mul_left 1728 symplecticGroupInProof_18), hc, hP, hD,
    hDle.trans (logBound_168 hε hε' hK coefficientNormInProof (Nat.le_of_dvd hN1 hadmImpl))⟩
end Corollaries
