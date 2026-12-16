module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HindepSubtypeUnivEquivTheory

open ZeroFreeHalfPlane

private theorem powBoundInProof_1761 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem cardLog_2 : ∀ c' : ℕ, ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ carrierInProof_13 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    carrierInProof_13 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x carrierInProof_13 Θ sc h η σ _ _ e N f D o ε W hx s hD0 hDLeMul_2 hONonneg_2 hOLePow hε0 hSubMemPow logInProof_151 hLogIdentity_85 hPostCarrier hf2 hSqrtEqBy cardInProof_125 hW
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := s.step.ge
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans s.isDedekindDomainNeIsIntegral.hPowLeH
  have listHeightLog : 0 < h := by linarith
  have hMulEqLeMulOfOneLeLeft_6 : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  have hL1Impl : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hL0Impl : 0 ≤ Real.log (h * sc.T) := by linarith
  have hLogEqBy_108 := s.hLogBound_8
  push_cast at hLogEqBy_108
  have hValueNonneg_36 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have hByIdentity_606 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left hL1Impl (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have hn0Impl : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have hAlgebraMapLeT : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) hL0Impl]
  have hLogEqLogLeLog_40 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl hMulEqLeMulOfOneLeLeft_6
  have hLogBound_37 : Real.log sc.T ≤ Θ := hLogEqLogLeLog_40.trans s.step.hT
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_3 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hLogEqBy_4 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have hMulIdentity_479 : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have hE2Nonneg_3 : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast hMulIdentity_479
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right hE2Nonneg_3 (by linarith)
  have hLogIdentity_103 : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hByIdentity_606 (by linarith)
  have hMulEqAdm : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have hEInProof_7 : carrierInProof_13 ≤ Θ := s.hLe_14
  have hValueNonneg_21 : 0 < η := s.hValuePos_2
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hMBound_10 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ hOneStrictBound_2).trans hSqrtEqBy
  have inlInr : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hT0Impl _
  have hGenEqBy : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    congr 1; ring
  have hTuImpl : sc.T = u ^ 4000 := by rw [hGenEqBy]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [hGenEqBy, h2]; exact cardInProof_125
  have hSqrtEqPow : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, hGenEqBy]; congr 1; norm_num
  have hMulLeU : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← hTuImpl, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact hPowLeT
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have hPowNonnegIdentity : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hMulLeU
  have hLeTransIdentity_108 : Θ ≤ u := by simpa using hPowNonnegIdentity 1 (by norm_num)
  have hOneDivIdentity_2 : (100 : ℝ) ≤ u := hLe_50.trans hLeTransIdentity_108
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hPowEqPowLePowRight_172 : u ^ 2 ≤ sc.T := by rw [hTuImpl]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have hv0Impl : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) hOneDivIdentity_2; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have hSqrtEqSqrtLeSqrt : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [hTuImpl, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact hMulEqAdm
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hSqrtEqBy
  · exact cardInProof_125.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  ·
    intro α
    have isPreconnectedInProof_12 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine powBoundInProof_1761 hT0Impl (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_40 hValueNonneg_36, mul_nonneg hValueNonneg_36 hL0Impl,
        mul_le_mul_of_nonneg_left hLogEqBy_4 hn0Impl]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left isPreconnectedInProof_12 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (hPostCarrier α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine powBoundInProof_1761 (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left hLogEqBy_4 hn0Impl, mul_nonneg hValueNonneg_36 hL0Impl]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneStrictBound_2) hSqrtEqSqrtLeSqrt
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (hPowNonnegIdentity 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := hPowEqPowLePowRight_172
  ·
    have hValuationEqOne : D ≤ h * u := hDLeMul_2.trans (mul_le_mul_of_nonneg_left hLeTransIdentity_108 listHeightLog.le)
    have transcendentalZMod : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 hValuationEqOne hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have hPowIdentity_10 : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have hPowEqBy_380 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right hOneDivIdentity_2 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [hTuImpl]
    linarith [mul_le_mul_of_nonneg_left hPowEqBy_380 listHeightLog.le]
  ·
    have hLeDivIffIdentity : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← hSqrtEqPow, Real.sqrt_eq_rpow, ← Real.rpow_neg hT0Impl.le]; exact hOLePow
    have hSqrtEqMulLeMul : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN hLeDivIffIdentity hONonneg_2 hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have hIsIntegralIdentity_15 : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos hFrameIdentity_4 10) (hPowNonnegIdentity 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one hv0Impl.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one hv0Impl.le (by linarith) (by norm_num)
    have p3Impl : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 hv0Impl.le
    rw [hTi]
    linarith
  · linarith [s.step.arithmeticPos]
  ·
    have hOneLeSM : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hMBound_10
      have h2 := Real.mul_self_sqrt hFrameIdentity_4.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hPowIdentity_665 : 0 ≤ Θ ^ 11 := by positivity
    have k1Impl : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ hLogBound_37 hLogEqLogNonneg_5 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOneLeSM hs0) hPowIdentity_665
    have k2Impl : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := hLe_50.trans (le_self_pow₀ hOneStrictBound_2 (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos hFrameIdentity_4 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right k2Impl hs0, mul_nonneg (pow_pos hFrameIdentity_4 13).le hs0]
  ·
    have hLogIdentity_40 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have htermImpl : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [hLogIdentity_40]
      have hidImpl : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg listHeightLog.le (mul_nonneg (by positivity) hL0Impl)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => htermImpl α
    have hK := mul_le_mul_of_nonneg_left key inlInr
    have hCardIdentity_155 : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [hCardIdentity_155]
    have hHMM : 0 < carrierInProof_13 := by linarith [s.hLe_20]
    have hLe_52 : η ≤ (carrierInProof_13 ^ 2)⁻¹ := by
      have := s.hLe_3
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg hHMM.le, Real.rpow_two] at this
    have hE0 : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have hMulBound_42 : ((e : ℝ) * Real.log 2) ^ 2 ≤ carrierInProof_13 ^ 2 := pow_le_pow_left₀ hE0 hLogIdentity_85 2
    have mulNonneg_18 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (carrierInProof_13 ^ 2)⁻¹ * carrierInProof_13 ^ 2 :=
            mul_le_mul hLe_52 hMulBound_42 (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hHMM.ne')
    have hPolynomialIdentityEqDistNonneg : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) inlInr) listHeightLog.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAlgebraMapLeT hn0Impl) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mulNonneg_18.trans hn1) hn0Impl) hP0
    have h10Impl : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right hPolynomialIdentityEqDistNonneg hE0]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left h10Impl hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) hPolynomialIdentityEqDistNonneg
    have hD := mul_le_mul_of_nonneg_left hMN listHeightLog.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 hn0Impl) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have hPowEqRpowLeOneOfOneLeOfNonpos : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg hT0Impl.le, inv_pow]; congr 1; rw [hGenEqBy]; congr 1; norm_num
    have hPowEqLeTrans_3 : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, hTuImpl, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have q2Impl : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one hv0Impl.le (by linarith) (by norm_num)
    have q3Impl := mul_le_mul_of_nonneg_left (q2Impl.trans hv1) (pow_nonneg hv0Impl.le 3600)
    rw [hTi, hPowEqLeTrans_3, hPowEqRpowLeOneOfOneLeOfNonpos, q]
    linarith [pow_nonneg hv0Impl.le 3600]
  ·
    have hScEqLeTrans_3 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg hT0Impl.le, inv_pow]; congr 1; rw [hGenEqBy]; congr 1; norm_num
    have hLe_80 : Θ⁻¹ ≤ η := (inv_le_comm₀ hValueNonneg_21 hFrameIdentity_4).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one hv0Impl.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos hFrameIdentity_4 11) (hPowNonnegIdentity 11 (by norm_num)))
    have e11 : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 hFrameIdentity_4.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [hScEqLeTrans_3, ← e11]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HindepSubtypeUnivEquivTheory
