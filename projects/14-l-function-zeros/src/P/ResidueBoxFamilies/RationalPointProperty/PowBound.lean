module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BoxNeZeroTheory.HceilPowRpowInvNatCastTheory

open ZeroFreeHalfPlane

theorem powBoundInProof_635 {ce C c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η ε Θ : ℝ} {m κ kl hMap N R : ℕ}
    (hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (toNNRealInProof_12 h : ℝ) ∧ (toNNRealInProof_12 h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (subringMvPolynomial_2 cf : ℕ) (β : ℝ), subringMvPolynomial_2 ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (subringMvPolynomial_2 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.isDedekindDomainNeIsIntegral
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTBound_2
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hh : 0 < h := hS.hh
  have hT2Impl : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega : 2 ≤ c)).trans hs.hPowLeH
  have intermediateFieldInProof_131 : sc.T ≤ h := by nlinarith
  have hhT : h ≤ h * sc.T := by nlinarith
  have hMulIdentity_533 : 100 * h ≤ h * sc.T := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith
  have hLogEqLeMulOfOneLeLeft : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.expLeAdd
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLLeY : sc.lo ≤ sc.Y := le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2
  have hcY : (h * sc.T) ^ c ≤ sc.Y := hs.mulBoundInProof_2.trans hLLeY
  have hY : h * sc.T ≤ sc.Y := hLogEqLeMulOfOneLeLeft.trans hcY
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith
  have hY0Impl : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.nBound
  have hSqrtBound_2 : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ hHahnSeriesIdentity hn1
  have hA0Impl : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY0Impl.le _
  have hG : h * sc.T ≤ sc.G := hLogEqLeMulOfOneLeLeft.trans hs.hPowBound_5
  have hFInProof_3 : h ≤ sc.G := hhT.trans hG
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := hTBound_2.trans sc.maxBound
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hPowLeT : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hc).trans hS.hPowBound_11
  have hPowBound_3 : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ hOneStrictBound_2 hc1 : Θ ≤ Θ ^ c).trans hS.hPowBound_11
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg hFrameIdentity_4 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg hFrameIdentity_4 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le hPowLeT
  have hPowEqLeTrans : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ hFrameIdentity_4
    nlinarith
  have hLamIdentity_3 : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos hY0Impl (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (toNNRealInProof_12 h : ℝ) = 2 / 5 * h := by
    unfold toNNRealInProof_12
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.hPowIdentity]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.realInProof_9
    nlinarith
  · have hm := hS.realInProof_9
    have hk := hS.realInProof_13
    have hk0Impl : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) hFrameIdentity_4
    linarith
  · have hτ : 0 < sc.τ := sc.valuePos_2
    have hLogCard_2 : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.hMulBound_3 hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ hHahnSeriesIdentity (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left hLogCard_2 hA0Impl
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le hA0Impl)
    have p3Impl : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left hLamIdentity_3 hτ.le
    rw [hsplit] at p3Impl
    nlinarith [p1, p2, p3Impl]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have q1Impl : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hFInProof_3 (sq_nonneg sc.G)
      have e3Impl : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [e3Impl]
      exact this
    have q2Impl : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have hMaxBoundIdentity : (κ : ℝ) ≤ sc.G := hS.realInProof_13.trans (hPowBound_3.trans sc.maxBound)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul hMaxBoundIdentity (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro subringMvPolynomial_2 cf β hCf hcf hβ formHeightInProof_10
    have hAddEqAbsNonneg : (subringMvPolynomial_2 : ℝ) ≤ sc.Y := by
      have : (subringMvPolynomial_2 : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.realInProof_20]
    have hcomapImpl : (subringMvPolynomial_2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hAddEqAbsNonneg m).trans (pow_le_pow_right₀ hHahnSeriesIdentity hS.natAbsLeSubgroup)
    have hPowEqPowPos_3 : 0 ≤ β * sc.T := mul_nonneg hβ.le hT0Impl.le
    have logInProof_149 : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ hPowEqPowPos_3 hb).trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ hPowEqPowPos_3 logInProof_149 c)
    have coeffInProof_53 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (hcY.trans hSqrtBound_2)
    calc (subringMvPolynomial_2 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcomapImpl hA0Impl) coeffInProof_53 (pow_nonneg hPowEqPowPos_3 _) (mul_nonneg hA0Impl hA0Impl)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := hLamIdentity_3

end ArtinLSeries.Base.BoxNeZeroTheory.HceilPowRpowInvNatCastTheory
