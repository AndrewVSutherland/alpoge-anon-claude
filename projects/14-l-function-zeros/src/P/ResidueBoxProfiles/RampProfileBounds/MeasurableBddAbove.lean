module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.CeilNonnegToNNRealEqZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem mulIdentity_458 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) (d • b) = (c : ℝ) * d * rangeIoi n a b := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem ofApplyIdentity_2 (c : ℝ≥0) (P : MatrixInProof) (h η : ℝ) : (c • P).of_applyInProof h η = c • P.of_applyInProof h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [MatrixInProof.of_applyInProof, hμ]

theorem distLeSqrt_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.rangeIoiLeMul w hX
  have h2 := J'.rangeIoiLeMul w hX
  have h3 := J.matrixLeDist_2 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have hE0 : 0 ≤ E := by
    have := sc.valuePos
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    positivity
  have hG : (c : ℝ) ^ 2 * rangeIoi sc.n a a + (d : ℝ) ^ 2 * rangeIoi sc.n b b -
      2 * (c * d * rangeIoi sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * rangeIoi sc.n a a = rangeIoi sc.n (c • a) (c • a) := by
      rw [mulIdentity_458]; ring
    have e2 : (d : ℝ) ^ 2 * rangeIoi sc.n b b = rangeIoi sc.n (d • b) (d • b) := by
      rw [mulIdentity_458]; ring
    have e3Impl : (c : ℝ) * d * rangeIoi sc.n a b = rangeIoi sc.n (c • a) (d • b) := by
      rw [mulIdentity_458]
    rw [e1, e2, e3Impl, hcd]
    ring
  have hd2Impl : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * radius (J.Y X) ^ 2 + (d : ℝ) ^ 2 * radius (J'.Y X) ^ 2 - 2 * (c * d * conePairing (J.Y X) (J'.Y X)) := by
    have hip : conePairing (c • J.Y X) (d • J'.Y X) = c * d * conePairing (J.Y X) (J'.Y X) := by
      rw [matrixIdentity_9]
    rw [← hip]
    unfold conePairing
    rw [valuationIdentity_3, valuationIdentity_3]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hd0Impl : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have coeffInProof_53 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE0, hd2Impl]
    have k1Impl : (c : ℝ) ^ 2 * radius (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (rangeIoi sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have k2Impl : (d : ℝ) ^ 2 * radius (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (rangeIoi sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have k3 : (c : ℝ) * d * (rangeIoi sc.n a b - E) ≤ c * d * conePairing (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 hd0Impl)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 hd0Impl) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem oneBound_51 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem valueEqZero_371 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem unfoldLeTransLe_4 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : RampProfiles.logbPrimeSmul r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < logInProof_13 η := by
  unfold RampProfiles.logbPrimeSmul at h
  unfold logInProof_13
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem measurableBddAbove {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {P : MatrixInProof} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (dirInProof_10 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k) :
    (c • P).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.hOneLeR
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := dirInProof_10 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' hjj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k hjj
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (oneBound_51 r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (valueEqZero_371 hN.hOneLeR η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine unfoldLeTransLe_4 (r := r) hN.hValuePos_2 hN.hValueNonpos i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end ArtinLSeries.CutOutInWeightImpl.CeilNonnegToNNRealEqZeroTheory
