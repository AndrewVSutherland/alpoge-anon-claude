module
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries

open Real CongruenceSubgroup

private lemma oneBound_113 (W : WeierstrassCurve ℤ) : 1 ≤ corollariesInProof_3 W := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma logBound_421 : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma logBound_507 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLeTransIdentity_35 : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have hMeasureLeAdd : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hLogBound_38 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have differentiableOnEqExp : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) hLeTransIdentity_35
  have h8Impl := logBound_421
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have hpowImpl : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul hLeTransIdentity_35 hpowImpl (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma powIdentity_496 {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem castRingHomWeierstrassCurve (hD : WeierstrassCurvePeriodPairCondition_9) (hS : NaturalInequalityAtWeierstrass) : NaturalInequalityAtWeierstrass_6 := by
  intro hbaseInProof_3 ε K hε hLtInProof_11 hK hnatImpl W hΔ hminImpl
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := hbaseInProof_3 W hΔ
  have genInProof_24 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := cRelationLinearCombination _ genInProof_24
  have hCoeffInProof_9 : IsGloballyMinimalCastRingHom W L f := ⟨hΔ, hminImpl, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, hdegImpl, hDle⟩ := hD W L M f hCoeffInProof_9
  refine ⟨L, M, f, c, D, hCoeffInProof_9, hdvd, hc, hper, hdegImpl, ?_⟩
  set N := corollariesInProof_3 W
  have hN : 1 ≤ N := oneBound_113 W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have hlev := logBound_507 hM hN hMN
  set S := maxInProof_4 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have oneLeExpExp := hS ε K hε hLtInProof_11 hK hnatImpl W hΔ hminImpl
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ sizeRoot ε K N ^ 2 := by
    rw [powIdentity_496 hS0]
    exact pow_le_pow_left₀ hr0 oneLeExpExp 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := hDle
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * sizeRoot ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end Corollaries
