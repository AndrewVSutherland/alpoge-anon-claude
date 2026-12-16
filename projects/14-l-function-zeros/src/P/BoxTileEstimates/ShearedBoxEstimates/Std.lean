module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.A2NegLeTheory

def colIdentity (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  hOneLeK_2 : 1 ≤ k
  hOneBound_19 : 1 ≤ σ
  hSBound_2 : σ ≤ s
  addBound_30 : 1 ≤ M
  hLe_47 : 2 ≤ Θ
  tEqLeSelfPowLe : 100 ≤ T
  hPowBound_70 : Θ ^ 2 ≤ Φ
  valuePos_9 : 0 < lo
  mulLeMulOfNonnegLeftLe : lo ≤ hi
  lamBound_5 : 4 * hi ≤ k * σ
  hValueNonneg_7 : 0 ≤ ϖ
  hOneLeK : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.algebraMapIff (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.hOneLeK_2]
  have hσ : 0 ≤ σ := by linarith [h.hOneBound_19]
  have hhi : 0 ≤ hi := by linarith [h.valuePos_9, h.mulLeMulOfNonnegLeftLe]
  have hM : 0 ≤ M := by linarith [h.addBound_30]
  have hs : 0 ≤ s := by linarith [h.hOneBound_19, h.hSBound_2]
  have hT : 0 ≤ T := by linarith [h.tEqLeSelfPowLe]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.hValueNonneg_7, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem colIdentityNonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ colIdentity k σ hi M T ϖ s := by
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := h.algebraMapIff
  unfold colIdentity
  linarith

theorem Std.mulLeColIdentity_3 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ colIdentity k σ hi M T ϖ s ∧ hi ^ 2 ≤ colIdentity k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ colIdentity k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ colIdentity k σ hi M T ϖ s := by
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := h.algebraMapIff
  unfold colIdentity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.algebraMapMapRingHom (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * colIdentity k σ hi M T ϖ s := by
  have hk := h.hOneLeK_2
  have hσ := h.hOneBound_19
  have hM := h.addBound_30
  have hΘ := h.hLe_47
  have hStd := h.hPowBound_70
  have hhi : 0 < hi := lt_of_lt_of_le h.valuePos_9 h.mulLeMulOfNonnegLeftLe
  have hs : 1 ≤ s := le_trans hσ h.hSBound_2
  have hk2Impl : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.tEqLeSelfPowLe]
  have natAddInProof_6 : 4 ≤ Φ := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe_6 : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, natAddInProof_6,
    by nlinarith, hMulEqOneLeMulOfOneLeOfOneLe_6, hs, by linarith [h.lamBound_5], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hk2Impl) hs
  · exact mul_nonneg (by linarith) (colIdentityNonneg h)

theorem Std.xLeColIdentity (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ colIdentity k σ hi M T ϖ s) :
    x ≤ Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, hMulEqOneLeMulOfOneLeOfOneLe_6, -, -, -, -⟩ := h.algebraMapMapRingHom
  exact hx.trans (le_mul_of_one_le_left (colIdentityNonneg h) (by linarith))

theorem Std.colIdentityBound (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * colIdentity k σ hi M T ϖ s) ≤ K * Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  have := mul_le_mul_of_nonneg_right hc logHeightInProof_8
  linarith

theorem Std.powBoundInProof_125 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, natAddInProof_6, hStd, -, -, -, -, -⟩ := h.algebraMapMapRingHom
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.hSBound_2 (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.hSBound_2])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.mulLeColIdentity (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ colIdentity k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, natAddInProof_6, -, -, -, -, -, -⟩ := h.algebraMapMapRingHom
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.powBoundInProof_1900 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, ht0Impl, ht1Impl, -, -, -, -, -, -, -⟩ := h.algebraMapMapRingHom
  obtain ⟨-, -, -, univPiFinset⟩ := h.algebraMapIff
  have hT0Impl : 0 < T := by linarith [h.tEqLeSelfPowLe]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left ht1Impl univPiFinset
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg univPiFinset ht0Impl.le

theorem powLeColIdentity_2 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S mulIdentityNatAbs_2 nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (hValueNonneg_155 : 0 ≤ mulIdentityNatAbs_2)
    (hnCImpl : mulIdentityNatAbs_2 ^ 2 ≤ S + T⁻¹) (hnz0 : 0 ≤ nz) (hnz : nz ≤ σ * mulIdentityNatAbs_2 + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, ht0Impl, ht1Impl, natAddInProof_6, hStd, hMulEqOneLeMulOfOneLeOfOneLe_6, hs1, -, hStd_2, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  obtain ⟨-, -, b3Impl, b4Impl⟩ := h.mulLeColIdentity_3
  obtain ⟨-, -, t3Impl, univPiFinset⟩ := h.algebraMapIff
  have coefficientNormInProof : 1 ≤ T := by linarith [h.tEqLeSelfPowLe]
  have hT0Impl : 0 < T := by linarith
  have hΘ := h.hLe_47
  have hMBound_10 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have hHcontIdentity : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ coefficientNormInProof)
  have hMulEqSqNonneg : mulIdentityNatAbs_2 ≤ M * Θ := by nlinarith [sq_nonneg (mulIdentityNatAbs_2 - 1)]
  have hk2Impl : 0 ≤ k ^ 2 := sq_nonneg k
  have z1Impl : nz ^ 2 ≤ (σ * mulIdentityNatAbs_2 + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ hnz0 hnz 2
  have z2Impl := mul_le_mul_of_nonneg_left z1Impl hk2Impl
  have powMemAddSubmonoid : k ^ 2 * σ ^ 2 * mulIdentityNatAbs_2 ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left hnCImpl (mul_nonneg hk2Impl (sq_nonneg σ))
  have hColIdentityEqDivEqMulInv : k ^ 2 * σ ^ 2 * T⁻¹ ≤ colIdentity k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact b4Impl
  have f1 : k ^ 2 * σ * mulIdentityNatAbs_2 ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left hMulEqSqNonneg (mul_nonneg hk2Impl hσ.le)
  have hLogEqLogNatCastNonneg_3 := h.powBoundInProof_125 hStd
  have hColIdentityEqMulLeMulOfNonnegLeft : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * colIdentity k σ hi M T ϖ s := mul_le_mul_of_nonneg_left b3Impl (by nlinarith)
  have f2 : k ^ 2 * σ * mulIdentityNatAbs_2 * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.powBoundInProof_1900
  have hLogEqLogNatCastNonneg_2 := h.mulLeColIdentity hStd x0 (x1.trans b4Impl)
  have f3Impl : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left hk2Impl hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have f4 : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left hHcontIdentity hk2Impl
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.hSBound_2 hk2Impl
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have f5 : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)) univPiFinset
      _ = _ := mul_one _
  have continuousLinearMapInProof := h.xLeColIdentity (f3Impl.trans b3Impl)
  have subgroupInProof_2 := h.xLeColIdentity (f4.trans b3Impl)
  have decayLog := h.xLeColIdentity (f5.trans b4Impl)
  have liftExistsNatGe := h.xLeColIdentity hColIdentityEqDivEqMulInv
  have dotProductInProof := h.colIdentityBound (c := 16) (by linarith [h.hOneLeK])
  have ex : k ^ 2 * (σ * mulIdentityNatAbs_2 + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * mulIdentityNatAbs_2 ^ 2 + 4 * (k ^ 2 * σ * mulIdentityNatAbs_2) +
      2 * (k ^ 2 * σ * mulIdentityNatAbs_2 * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at z2Impl
  linarith

theorem fLeColIdentity (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F stdInProof_6 : ℝ} (hValueNonneg_112 : 0 ≤ stdInProof_6) (hLe_122 : stdInProof_6 ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, natAddInProof_6, -, -, -, -, -, -⟩ := h.algebraMapMapRingHom
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := h.algebraMapIff
  have hinImpl : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ colIdentity k σ hi M T ϖ s := by unfold colIdentity; linarith
  have h2 := h.mulLeColIdentity hLe_122 (by linarith) hinImpl
  have h3 := h.colIdentityBound (c := 1) (by linarith [h.hOneLeK])
  linarith

theorem mvPolynomialLePow_8 (h : Std k σ lo hi M Θ T ϖ s Φ K) (mvPolynomialBound_4 : ℝ) (hcXImpl : 0 ≤ mvPolynomialBound_4) (hK : 16 * mvPolynomialBound_4 + 3 ≤ K)
    {S mulIdentityNatAbs_2 existsNumberFieldFinrank evalTaylor_4 mvPolynomialInProof_4 : ℝ} (hnCImpl : mulIdentityNatAbs_2 ^ 2 ≤ S + T⁻¹) (hnfImpl : 2 * (k * σ) * evalTaylor_4 - (k * σ) ^ 2 * mulIdentityNatAbs_2 ^ 2 ≤ existsNumberFieldFinrank ^ 2)
    (hip : k * σ * S + mvPolynomialInProof_4 - (mvPolynomialBound_4 * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ evalTaylor_4) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * mvPolynomialInProof_4 - K * Φ * M * colIdentity k σ hi M T ϖ s ≤ existsNumberFieldFinrank ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, ht0Impl, ht1Impl, natAddInProof_6, hStd, hMulEqOneLeMulOfOneLeOfOneLe_6, hs1, hMulBound_45, hStd_2, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  obtain ⟨b1Impl, -, b3Impl, b4Impl⟩ := h.mulLeColIdentity_3
  obtain ⟨t1, -, t3Impl, univPiFinset⟩ := h.algebraMapIff
  have hk1Impl := h.hOneLeK_2
  have hMulLeCard : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hTBound_3 : Θ ^ 2 ≤ Φ := h.hPowBound_70
  have hMulIdentity_395 : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.powBoundInProof_1900
  have hValueEqZero_27 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 hValueEqZero_27
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = mvPolynomialBound_4 * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have q1Impl : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have hPowEqMulNonneg_4 : 0 ≤ mvPolynomialBound_4 * Θ ^ 2 := mul_nonneg hcXImpl (sq_nonneg Θ)
  have q2Impl : 2 * (k * σ) * (mvPolynomialBound_4 * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (mvPolynomialBound_4 * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1Impl hPowEqMulNonneg_4) (by linarith)
  have powEqMul_8 : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * mvPolynomialBound_4 * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * mvPolynomialBound_4 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (mvPolynomialBound_4 * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have powEqEquivPerm : 2 * (k * σ) * (mvPolynomialBound_4 * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * mvPolynomialBound_4 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * mvPolynomialBound_4 * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have hColIdentityEqDivEqMulInv : k ^ 2 * σ ^ 2 * T⁻¹ ≤ colIdentity k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact b4Impl
  have a1 := mul_le_mul_of_nonneg_left (h.mulLeColIdentity hTBound_3 t1 b1Impl) hcXImpl
  have a2 := mul_le_mul_of_nonneg_left
    ((h.powBoundInProof_125 hTBound_3).trans (mul_le_mul_of_nonneg_left b3Impl hMulIdentity_395)) hcXImpl
  have a3 := mul_le_mul_of_nonneg_left (h.mulLeColIdentity hTBound_3 x0 (x1.trans b4Impl)) hcXImpl
  have ackBound_2 := h.xLeColIdentity hColIdentityEqDivEqMulInv
  have dotProductInProof := h.colIdentityBound (c := 16 * mvPolynomialBound_4 + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * colIdentity k σ hi M T ϖ s := by
    rw [powEqMul_8]
    have := q2Impl.trans_eq powEqEquivPerm
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have l2Impl : (k * σ) ^ 2 * mulIdentityNatAbs_2 ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left hnCImpl (sq_nonneg _)
  linarith

theorem matrixLeMul_9 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU matrixInProof_89 stdMatrix stdMatrix_2 : ℝ} (hm : ms = mU + matrixInProof_89) (hm0 : 0 ≤ ms)
    (hn0Impl : 0 ≤ stdMatrix) (hn : stdMatrix ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * stdMatrix) ≤ stdMatrix_2) :
    -(k * hi * (σ * matrixInProof_89 + σ * mU)) - K * Φ * M * colIdentity k σ hi M T ϖ s ≤ hi * stdMatrix_2 := by
  obtain ⟨hk, hσ, hhi, hM, ht0Impl, ht1Impl, natAddInProof_6, hStd, hMulEqOneLeMulOfOneLeOfOneLe_6, hs1, hMulBound_45, hStd_2, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  obtain ⟨-, -, b3Impl, b4Impl⟩ := h.mulLeColIdentity_3
  have hΘ := h.hLe_47
  have hMBound_10 : 1 ≤ M * Θ := by nlinarith
  have hnle : stdMatrix ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have hColIdentityEqDivEqMulInv : k ^ 2 * σ ^ 2 * T⁻¹ ≤ colIdentity k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact b4Impl
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left hMulBound_45 (mul_nonneg (mul_nonneg hk.le hσ.le) ht0Impl.le)
  have hSumLeSumIdentity := h.xLeColIdentity hColIdentityEqDivEqMulInv
  have hMulEqMulLeMulOfNonnegLeft_18 : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left hMulBound_45 hk.le
  have a2 : k * hi * stdMatrix ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul hMulEqMulLeMulOfNonnegLeft_18 hnle hn0Impl (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.powBoundInProof_125 hStd).trans (mul_le_mul_of_nonneg_left b3Impl (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * stdMatrix ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hMulEqMulLeMulOfNonnegLeft_18 hu0) hnle hn0Impl
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.powBoundInProof_1900
  have hInlEqA3 := h.mulLeColIdentity hStd x0 (x1.trans b4Impl)
  have dotProductInProof := h.colIdentityBound (c := 4) (by linarith [h.hOneLeK])
  subst hm
  linarith

theorem powLeColIdentity (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny hLamEqLamSubmodule : ℝ} (hNyNonneg : 0 ≤ ny) (hny : ny ≤ hi * hLamEqLamSubmodule + 2)
    (hValueNonneg_88 : 0 ≤ hLamEqLamSubmodule) (hAddBound_16 : hLamEqLamSubmodule ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, ht0Impl, ht1Impl, natAddInProof_6, hStd, hMulEqOneLeMulOfOneLeOfOneLe_6, hs1, hMulBound_45, hStd_2, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  obtain ⟨-, b2Impl, b3Impl, -⟩ := h.mulLeColIdentity_3
  have e1 : ny ^ 2 ≤ (hi * hLamEqLamSubmodule + 2) ^ 2 := pow_le_pow_left₀ hNyNonneg hny 2
  have e2 : (hi * hLamEqLamSubmodule + 2) ^ 2 ≤ 2 * (hi ^ 2 * hLamEqLamSubmodule ^ 2) + 8 := by nlinarith [sq_nonneg (hi * hLamEqLamSubmodule - 2)]
  have e3Impl : hi ^ 2 * hLamEqLamSubmodule ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hAddBound_16 (sq_nonneg hi)
  have e4 := h.mulLeColIdentity hStd (sq_nonneg hi) b2Impl
  have e6 : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hMulEqOneLeMulOfOneLeOfOneLe_6) (sub_nonneg.2 hStd_2)]
  have e7Impl : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * colIdentity k σ hi M T ϖ s := mul_le_mul_of_nonneg_left b3Impl (by linarith)
  have dotProductInProof := h.colIdentityBound (c := 4) (by linarith [h.hOneLeK])
  linarith

theorem xLeSqrt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem mulLeColIdentity_2 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg existsNumberFieldFinrank stdInProof_6 : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (hCastSuccIdentity : -(M * Θ * hi) ≤ Dg) (hValueNonneg_112 : 0 ≤ stdInProof_6) (hLe_122 : stdInProof_6 ≤ Φ) (polyMemSymplecticGroup : 0 ≤ existsNumberFieldFinrank)
    (hnfImpl : existsNumberFieldFinrank ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + stdInProof_6 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * existsNumberFieldFinrank ≤ K * Φ * M * colIdentity k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, ht0Impl, ht1Impl, natAddInProof_6, hStd, hMulEqOneLeMulOfOneLeOfOneLe_6, hs1, hMulBound_45, hStd_2, logHeightInProof_8⟩ := h.algebraMapMapRingHom
  obtain ⟨-, -, b3Impl, -⟩ := h.mulLeColIdentity_3
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := h.algebraMapIff
  have hΘ := h.hLe_47
  have hMulLeCard : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := colIdentityNonneg h
  have hB1 : 1 ≤ colIdentity k σ hi M T ϖ s := hStd_2.trans b3Impl
  have hinImpl : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ colIdentity k σ hi M T ϖ s := by unfold colIdentity; linarith
  have d3 := h.mulLeColIdentity hLe_122 (by linarith) hinImpl
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp hCastSuccIdentity) (by linarith)
  have valuationIdentity_8 : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.lamBound_5]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ colIdentity k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.hSBound_2 hk.le
    have a2 := mul_le_mul_of_nonneg_right h.hOneLeK_2 (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have valueEqZero_18 : (k * σ) ^ 2 ≤ colIdentity k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ hMulLeCard e1 2
  have hColIdentityIdentity_7 : (k * σ) ^ 2 * (M * Θ) ≤ colIdentity k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul valueEqZero_18 (by have := mul_le_mul_of_nonneg_left hStd (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hPowStrictBound_3 : 4 ≤ Φ * M * colIdentity k σ hi M T ϖ s := by
    have := mul_le_mul hMulEqOneLeMulOfOneLeOfOneLe_6 hB1 (by norm_num) (by linarith); linarith
  have eventuallyMem : 4 * (Φ * M * colIdentity k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * colIdentity k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right hMulEqOneLeMulOfOneLeOfOneLe_6 (mul_nonneg (by linarith) (sq_nonneg _))
  have hPowEqDvd : 4 * (Φ * M * colIdentity k σ hi M T ϖ s) ≤ (Φ * M * colIdentity k σ hi M T ϖ s) * (Φ * M * colIdentity k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right hPowStrictBound_3 logHeightInProof_8
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.hOneLeK h.hOneLeK (by norm_num) (by linarith [h.hOneLeK]); linarith
  have addSubmonoidInProof_2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * colIdentity k σ hi M T ϖ s))
  have hsq : (2 * existsNumberFieldFinrank) ^ 2 ≤ (K * Φ * M * colIdentity k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * colIdentity k σ hi M T ϖ s := by
    have := h.colIdentityBound (c := 0) (by linarith [h.hOneLeK]); linarith
  exact xLeSqrt hW hsq

end ArtinLSeries.BoxTileEstimates.A2NegLeTheory
