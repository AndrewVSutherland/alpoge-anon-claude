module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArtinLSeries.FamilyOperations

private theorem elimPos_7 {T S Θ h τ Y z U M q : ℝ} {n r' : ℕ}
    (hT : 100 ≤ T) (hS : 10 ≤ S) (hST : S ^ 2 ≤ T) (hr' : (r' : ℝ) ≤ S) (hFrameIdentity_4 : 0 ≤ Θ) (hΘ : Θ ≤ S)
    (hLogLeS_3 : Real.log h ≤ S) (hh : 1 ≤ h) (hU : z + 20 * Real.log T + S ^ 2 ≤ U) (hz : 1 ≤ z)
    (hq0Impl : 0 ≤ q) (hq : Real.log q ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log T - 2 * r') (hτ : h⁻¹ ≤ τ) (hY : n * Real.log Y ≤ Θ)
    (hn : 1 ≤ n) :
    ∃ Q₀ FixMemMvPolynomialSymplecticGroup : ℕ, 0 < Q₀ ∧ 0 < FixMemMvPolynomialSymplecticGroup ∧ M * T ^ 4 ≤ Q₀ ∧ 10 * Y ^ n * T ≤ τ * Q₀ ∧
      4 ^ r' * (r' + 1) * T ^ 10 * (Q₀ : ℝ) ≤ FixMemMvPolynomialSymplecticGroup ∧ q * T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup ∧ Real.log FixMemMvPolynomialSymplecticGroup ≤ U := by
  obtain ⟨L, rfl⟩ : ∃ L, T = Real.exp L := ⟨Real.log T, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨H, rfl⟩ : ∃ H, h = Real.exp H := ⟨Real.log h, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = Real.exp m := ⟨Real.log M, (Real.exp_log (by linarith)).symm⟩
  simp only [Real.log_exp] at hU hM hLogLeS_3
  have hL : 0 ≤ L := by
    by_contra hneg
    have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
    rw [Real.exp_zero] at this
    linarith
  have h11Impl : (11 : ℝ) ≤ Real.exp L := by linarith
  have hLogIdentity_131 : (4 : ℝ) ≤ Real.exp L := by linarith
  have extInProof_4 : 4 * S ≤ S ^ 2 := by nlinarith
  have h4 : (4 : ℝ) ^ r' ≤ Real.exp (2 * r') := by
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc (4 : ℝ) ^ r' ≤ Real.exp 2 ^ r' := pow_le_pow_left₀ (by norm_num) e2 r'
      _ = Real.exp (2 * r') := by rw [← Real.exp_nat_mul, mul_comm]
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp L := by nlinarith
  have hSqrtBound_2 : Y ^ n ≤ Real.exp Θ := by
    rcases eq_or_ne Y 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact (Real.exp_pos _).le
    · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (n * Real.log Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hY
  have hqz : q ≤ Real.exp z := by
    rcases eq_or_lt_of_le hq0Impl with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc q = Real.exp (Real.log q) := (Real.exp_log h0).symm
        _ ≤ Real.exp z := Real.exp_le_exp.mpr hq
  have hValuationIdentity_3 : (0 : ℝ) ≤ Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  have hExpBound_15 : Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H ≤
      (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) := Nat.le_ceil _
  have hExpStrictBound_2 : (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) <
      Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 := Nat.ceil_lt_add_one hValuationIdentity_3
  have hNormEqLtOfLeOfLt_3 : 0 < Real.exp m * Real.exp L ^ 4 := by positivity
  have hExpIdentity_7 : 0 < 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  set Q₀ : ℕ := ⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ with inrInProof_38
  have hPosOfNeZeroIdentity_5 : (0 : ℝ) < Q₀ := by linarith
  have hA : (0 : ℝ) < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 := by positivity
  have aevalInProof_86 : 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1) :=
    mul_le_mul_of_nonneg_left hExpStrictBound_2.le hA.le
  have hLogLePow_13 : 0 ≤ q * Real.exp L ^ 10 := by positivity
  have ht1Impl : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp (U - 20 * L - 2 * r') * Real.exp L ^ 4)) := by gcongr
      _ = Real.exp (U - 4 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have hb : 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 ≤
      Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H) := by
    have hp : 1 ≤ Real.exp Θ * Real.exp L * Real.exp H := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hH : 0 ≤ H := by
        by_contra hneg
        have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
        rw [Real.exp_zero] at this
        linarith
      exact Real.one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_right h11Impl (le_trans zero_le_one hp)
    linarith
  have ht2Impl : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (10 * Real.exp Θ * Real.exp L * Real.exp H + 1)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (10 * Real.exp Θ * Real.exp L * Real.exp H + 1))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H))) := by gcongr
      _ = Real.exp (2 * r' + Θ + H + 14 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have addBound_7 : 4 * (q * Real.exp L ^ 10) ≤ Real.exp U := by
    calc 4 * (q * Real.exp L ^ 10) ≤ Real.exp L * (Real.exp z * Real.exp L ^ 10) := by gcongr
      _ = Real.exp (z + 11 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by nlinarith)
  have idealMembershipAddBound : (4 : ℝ) ≤ Real.exp U := le_trans hLogIdentity_131 (Real.exp_le_exp.mpr (by nlinarith))
  have eqvInProof_52 : (0 : ℝ) ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10 := by positivity
  have hLeCeilIdentity_8 := Nat.le_ceil (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10)
  have hCeilLtAddOneIdentity := Nat.ceil_lt_add_one eqvInProof_52
  set FixMemMvPolynomialSymplecticGroup : ℕ := ⌈4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10⌉₊ with hOneLeMul_3
  have hExpEqMulPos_2 : 0 < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ := mul_pos hA hPosOfNeZeroIdentity_5
  have hEnv_3 : (0 : ℝ) < FixMemMvPolynomialSymplecticGroup := by linarith
  refine ⟨Q₀, FixMemMvPolynomialSymplecticGroup, by exact_mod_cast hPosOfNeZeroIdentity_5, by exact_mod_cast hEnv_3, by linarith, ?_, by linarith,
    by linarith, ?_⟩
  · calc 10 * Y ^ n * Real.exp L ≤ 10 * Real.exp Θ * Real.exp L := by gcongr
      _ = (Real.exp H)⁻¹ * (10 * Real.exp Θ * Real.exp L * Real.exp H) := by
        rw [inv_mul_eq_div, eq_div_iff (Real.exp_pos H).ne']
      _ ≤ τ * Q₀ := mul_le_mul hτ (by linarith) hExpIdentity_7.le (le_trans (by positivity) hτ)
  · rw [Real.log_le_iff_le_exp hEnv_3]
    linarith

theorem neZeroLeLog_2 {c : ℕ} (hc : 4000 ≤ c) {Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {z lo U envInProof US zc δ δ₁ o e Λ : ℝ}
    (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hR : ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ)
    {q M : ℕ} (hq : Real.log q ≤ z) (hz : 1 ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log sc.T - 2 * artinLSeriesCutOutInWeight β r) :
    ∃ Q₀ FixMemMvPolynomialSymplecticGroup : ℕ, 0 < Q₀ ∧ 0 < FixMemMvPolynomialSymplecticGroup ∧ (M : ℝ) * sc.T ^ 4 ≤ Q₀ ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ ∧
      4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * (Q₀ : ℝ) ≤ FixMemMvPolynomialSymplecticGroup ∧ (q : ℝ) * sc.T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup ∧
      Real.log FixMemMvPolynomialSymplecticGroup ≤ U := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowEqLeTrans_10 : (10 : ℝ) ≤ sc.T ^ (1 / 4000 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hR.env.subfieldIdentity_2.1
    have h2 : ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (10 : ℝ) = ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h2.symm
      _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hS2 : sc.T ^ (1 / 2000 : ℝ) = (sc.T ^ (1 / 4000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hST : (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← hS2]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.realInProof_8
  have hSBound_6 : Θ ≤ sc.T ^ (1 / 4000 : ℝ) := by
    rcases le_or_gt Θ 1 with h1 | h1
    · linarith
    · have h2 : Θ ^ (4000 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ h1.le hc) hR.env.hPowBound_10
      have h3 : (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]; norm_num
      calc Θ = (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
        _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hh : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have hU : z + 20 * Real.log sc.T + (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ U := by
    rw [← hS2]; exact hR.arithmeticAllDegreesFormLe
  exact elimPos_7 sc.tEqLeSelfPowLe hPowEqLeTrans_10 hST (le_trans hR.realInProof_8 hSBound_6) hFrameIdentity_4 hSBound_6 hR.logBound_63 hh hU hz
    (Nat.cast_nonneg _) hq (by exact_mod_cast hM1) hM hR.env.hLe_13 hR.env.hLogBound_7 sc.nBound

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
