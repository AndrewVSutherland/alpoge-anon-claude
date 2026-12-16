module

public import P.ResidueBoxFamilies.ProductApproximation.OneLeLog

@[expose] public section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.RpowNegOneLeLogIffExpLeTheory

theorem powLeLog_4 {h T : ℝ} (hh : 1 ≤ h) (hT : 100 ≤ T) : 1 ≤ Real.log (h * T) := by
  rw [Real.le_log_iff_exp_le (mul_pos (by linarith) (by linarith))]
  have := Real.exp_one_lt_d9
  nlinarith

theorem sqrtBound_23 {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10000) : Real.sqrt η ≤ 1 / 100 ∧ η ≤ Real.sqrt η := by
  have hs : Real.sqrt η ≤ 1 / 100 := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨hs, ?_⟩
  have := Real.mul_self_sqrt h0.le
  have := Real.sqrt_nonneg η
  nlinarith

theorem mulBoundInProof_212 {ε s n q C : ℝ} (hε0 : 0 ≤ ε) (hs : 0 ≤ s) (hn : 1 ≤ n) (hq : 20 * n ≤ q) (hC : C ≤ n)
    (h : (ε + s) * n * q ^ 2 ≤ n ^ 2) : C * ε ≤ 1 / 400 := by
  have hn0Impl : 0 ≤ n := by linarith
  have q1Impl : ε * n * q ^ 2 ≤ n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn0Impl) (sq_nonneg _)) h
  have q2Impl : ε * n * (20 * n) ^ 2 ≤ ε * n * q ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq 2) (mul_nonneg hε0 hn0Impl)
  have q3Impl : ε * (400 * n) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have q4Impl : ε * (400 * n) ≤ 1 := le_of_mul_le_mul_right q3Impl (pow_pos (by linarith) 2)
  nlinarith [mul_le_mul_of_nonneg_right hC hε0]

theorem castDiv {lo C n a q q₁ L : ℝ} (hL0Impl : 0 < L) (hL1Impl : L ≤ 1) (shortInProof_3 : 0 ≤ C * n) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hdiff : q - q₁ ≤ C * n) (hlo : lo + (C + 20) * n + 4 * a ≤ q * L) : lo ≤ (q₁ - 3 * a - 8 * n) * L := by
  have h1 : (q - C * n) * L ≤ q₁ * L := mul_le_mul_of_nonneg_right (by linarith) hL0Impl.le
  have h2 : (3 * a + 8 * n) * L ≤ 3 * a + 8 * n := mul_le_of_le_one_right (by linarith) hL1Impl
  have h3 : C * n * L ≤ C * n := mul_le_of_le_one_right shortInProof_3 hL1Impl
  nlinarith

theorem rankBound {S D C h W ρ X Θ : ℝ} (hΘ : 100 ≤ Θ) (hS0 : 0 ≤ S) (hS : S ≤ 2 * Θ) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) (hC0Impl : 0 ≤ C) (realInProof_72 : C ≤ Θ) (hh : 0 ≤ h) (hPolynomialGtAlgebraMap : 0 ≤ W) (hW : W ≤ Θ) (kInProof : 0 ≤ ρ)
    (hρ : ρ ≤ 2 * Θ) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ 2 * Θ) :
    0 ≤ S * D + C * h * W * ρ * X ∧ S * D + C * h * W * ρ * X + h ≤ h * Θ ^ 6 := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have t1 : S * D ≤ 2 * Θ * (h * Θ) := mul_le_mul hS hD hD0 (by linarith)
  have p1 : 0 ≤ C * h := mul_nonneg hC0Impl hh
  have p2 : 0 ≤ C * h * W := mul_nonneg p1 hPolynomialGtAlgebraMap
  have p3Impl : 0 ≤ C * h * W * ρ := mul_nonneg p2 kInProof
  have t2 : C * h * W * ρ * X ≤ Θ * h * Θ * (2 * Θ) * (2 * Θ) := by
    have a1 := mul_le_mul_of_nonneg_right realInProof_72 hh
    have a2 := mul_le_mul a1 hW hPolynomialGtAlgebraMap (mul_nonneg hFrameIdentity_4 hh)
    have a3 := mul_le_mul a2 hρ kInProof (mul_nonneg (mul_nonneg hFrameIdentity_4 hh) hFrameIdentity_4)
    exact mul_le_mul a3 hX hClosedBallMembership (mul_nonneg (mul_nonneg (mul_nonneg hFrameIdentity_4 hh) hFrameIdentity_4) (by linarith))
  refine ⟨add_nonneg (mul_nonneg hS0 hD0) (mul_nonneg p3Impl hClosedBallMembership), ?_⟩
  have hTBound_3 : 10000 ≤ Θ ^ 2 := by nlinarith
  have hPowEqPowPos_2 : 0 ≤ h * Θ ^ 4 := mul_nonneg hh (by positivity)
  have k1Impl : h * Θ ^ 4 * 10000 ≤ h * Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_left hTBound_3 hPowEqPowPos_2
  have k2Impl : h * 1 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hh
  have k3 : h * Θ ^ 2 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hh
  nlinarith

theorem powBoundInProof_725 {N D Y C h W n ε E Θ : ℝ} (hΘ : 100 ≤ Θ) (inlInr : 0 ≤ N) (hN : N ≤ Θ ^ 451)
    (hD : D ≤ h * Θ ^ 6) (hY : 0 ≤ Y) (hC0Impl : 0 ≤ C) (hC : C ≤ Θ) (hh : 0 ≤ h) (hPolynomialGtAlgebraMap : 0 ≤ W) (hW : W ≤ Θ)
    (hn0Impl : 0 ≤ n) (hn : n ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hE0 : 0 ≤ E) (hE : E ≤ Θ) :
    N * (D - Y) + C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ h * Θ ^ 700 := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have mulVecAddMulVecSmul : 0 ≤ h * Θ ^ 6 := mul_nonneg hh (by positivity)
  have p1 : N * (D - Y) ≤ Θ ^ 451 * (h * Θ ^ 6) :=
    (mul_le_mul_of_nonneg_left (by linarith) inlInr).trans (mul_le_mul_of_nonneg_right hN mulVecAddMulVecSmul)
  have a1 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hn0Impl hn 2
  have a2 : ε * n * E ^ 2 ≤ 1 * Θ * Θ ^ 2 :=
    mul_le_mul (mul_le_mul hε hn hn0Impl zero_le_one) (pow_le_pow_left₀ hE0 hE 2) (sq_nonneg _) (by positivity)
  have a3 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have a4Impl : n ^ 2 + ε * n * E ^ 2 ≤ 2 * Θ ^ 3 := by nlinarith
  have ackBound_2 : 0 ≤ n ^ 2 + ε * n * E ^ 2 := by positivity
  have p2 : C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ Θ * h * Θ * Θ ^ 451 * (2 * Θ ^ 3) := by
    have b1Impl := mul_le_mul_of_nonneg_right hC hh
    have b2Impl := mul_le_mul b1Impl hW hPolynomialGtAlgebraMap (mul_nonneg hFrameIdentity_4 hh)
    have b3Impl := mul_le_mul b2Impl hN inlInr (mul_nonneg (mul_nonneg hFrameIdentity_4 hh) hFrameIdentity_4)
    exact mul_le_mul b3Impl a4Impl ackBound_2 (by positivity)
  have k : Θ ^ 457 + 2 * Θ ^ 456 ≤ Θ ^ 700 := by
    have e1 : Θ ^ 457 = Θ ^ 456 * Θ := pow_succ _ _
    have e2 : Θ ^ 458 = Θ ^ 456 * Θ ^ 2 := by ring
    have c1 : Θ ^ 456 * Θ + 2 * Θ ^ 456 ≤ Θ ^ 456 * Θ ^ 2 := by
      have : 0 ≤ Θ ^ 456 := by positivity
      have q : Θ + 2 ≤ Θ ^ 2 := by nlinarith
      calc Θ ^ 456 * Θ + 2 * Θ ^ 456 = Θ ^ 456 * (Θ + 2) := by ring
        _ ≤ Θ ^ 456 * Θ ^ 2 := mul_le_mul_of_nonneg_left q this
    have c2 : Θ ^ 458 ≤ Θ ^ 700 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    calc Θ ^ 457 + 2 * Θ ^ 456 = Θ ^ 456 * Θ + 2 * Θ ^ 456 := by rw [e1]
      _ ≤ Θ ^ 456 * Θ ^ 2 := c1
      _ = Θ ^ 458 := by ring
      _ ≤ Θ ^ 700 := c2
  have k' := mul_le_mul_of_nonneg_left k hh
  nlinarith

theorem powBoundInProof_647 {Θ T o s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (hPowBound_134 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ)) (hONonneg_2 : 0 ≤ o)
    (ho : o ≤ T ^ (-(13 / 20 : ℝ))) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    Θ * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤
      Θ ^ 300 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hT0Impl : 0 < T := by linarith
  have key : ∀ x, x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ)) →
      x ≤ T ^ (-(1 / 2 : ℝ)) := fun x hx => RpowNegRpowPosOfPosTheory.logLeMax hΘ hT hPowBound_134 hx
  have ha0 : 0 ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hb0Impl : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  generalize T ^ (-(13 / 20 : ℝ)) = a at *
  generalize T ^ (-(9 / 10 : ℝ)) = b at *
  have hPowEqLeSelfPow_51 : Θ ≤ Θ ^ 227 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have hPowEqOneLePow_106 : 1 ≤ Θ ^ 226 := one_le_pow₀ hOneStrictBound_2
  have hPowEqPowSucc_15 : Θ ^ 227 = Θ ^ 226 * Θ := pow_succ _ _
  have hPrimrecSuccEqZero_11 : Θ * o ≤ Θ * a := mul_le_mul_of_nonneg_left ho hFrameIdentity_4
  have hPowEqMulLeMulOfNonnegRight : Θ * a ≤ Θ ^ 227 * a := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_51 ha0
  have hb : b ≤ Θ ^ 226 * b := by nlinarith
  have h2 : Θ * o + b + b ≤ Θ ^ 227 * a + 3 * Θ ^ 226 * b := by nlinarith
  have h3 : s * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * o + b + b) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  refine ⟨key _ (by linarith), key _ h2, key _ ?_, ?_⟩
  · have : Θ ^ 226 * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * a + b + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Θ ^ 226 * (Θ * a + b + b) = Θ ^ 227 * a + 2 * (Θ ^ 226 * b) := by rw [hPowEqPowSucc_15]; ring
    nlinarith
  · have e : Θ ^ 226 * (Θ * o + b + b) = Θ ^ 227 * o + 2 * (Θ ^ 226 * b) := by rw [hPowEqPowSucc_15]; ring
    have hPowEqPowLePowRight_208 : Θ ^ 227 ≤ Θ ^ 300 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have primrecGtPair : 4 * Θ ^ 226 ≤ Θ ^ 227 := by rw [hPowEqPowSucc_15]; nlinarith
    have q1Impl : Θ ^ 227 * o ≤ Θ ^ 300 * o := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_208 hONonneg_2
    have q2Impl : 4 * Θ ^ 226 * b ≤ Θ ^ 300 * b := mul_le_mul_of_nonneg_right (primrecGtPair.trans hPowEqPowLePowRight_208) hb0Impl
    nlinarith

theorem filterLeDist {n δ δ₁ η s C : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁) (hs : 0 ≤ s) (hη : η ≤ s)
    (hC : 600 ≤ C) :
    Real.sqrt (30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η)) ≤ Real.sqrt (C * n * (δ + δ₁ + s)) := by
  apply Real.sqrt_le_sqrt
  have hX : 0 ≤ n * (δ + δ₁ + s) := mul_nonneg hn (by linarith)
  have k1Impl : 30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η) ≤ 480 * (n * (δ + δ₁ + s)) := by
    have : 2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η ≤ 16 * (δ + δ₁ + s) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have k2Impl : 480 * (n * (δ + δ₁ + s)) ≤ C * (n * (δ + δ₁ + s)) := mul_le_mul_of_nonneg_right (by linarith) hX
  calc _ ≤ 480 * (n * (δ + δ₁ + s)) := k1Impl
    _ ≤ C * (n * (δ + δ₁ + s)) := k2Impl
    _ = C * n * (δ + δ₁ + s) := by ring

theorem existsMatrixDiagonal {Θ T N s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (hPowBound_143 : Θ ^ 460 ≤ T ^ (1 / 2000 : ℝ)) (inlInr : 0 ≤ N)
    (hN : N ≤ Θ ^ 451) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    N ≤ T ^ (1 / 2000 : ℝ) ∧ (Θ ^ 18) ^ 13 * s ≤ Θ ^ 700 ∧ (Θ ^ 18) ^ 11 * N ≤ Θ ^ 700 ∧
      2 * N * T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hT0Impl : 0 < T := by linarith
  have hPowEqPowLePowRight_187 : Θ ^ 451 ≤ Θ ^ 460 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  refine ⟨hN.trans (hPowEqPowLePowRight_187.trans hPowBound_143), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    calc Θ ^ (18 * 13) * s ≤ Θ ^ (18 * 13) * Θ ^ 226 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Θ ^ 460 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  · rw [← pow_mul]
    calc Θ ^ (18 * 11) * N ≤ Θ ^ (18 * 11) * Θ ^ 451 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Θ ^ 649 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  · have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; norm_num
    have hPowEqPowSucc_14 : Θ ^ 452 = Θ ^ 451 * Θ := pow_succ _ _
    have k1Impl : 2 * N ≤ Θ ^ 452 := by
      have : 0 ≤ Θ ^ 451 := by positivity
      nlinarith
    have k2Impl : Θ ^ 452 ≤ T ^ (1 / 2000 : ℝ) := (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hPowBound_143
    have k3 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right (k1Impl.trans (k2Impl.trans k3)) (inv_nonneg.mpr hT0Impl.le)

theorem mulLeAdd_22 {U t Θ : ℝ} (hΘ : 100 ≤ Θ) (ht : Θ ^ 9 ≤ t) (extInProof : t / 8 ≤ U) (hU2Impl : U ≤ t / 4) :
    t / 32 ≤ U ∧ U ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ ∧ U - 3 * Θ ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ - Θ ^ 6 ∧
      U - 3 * Θ - Θ ^ 6 ≤ t / 2 ∧ U ≤ t := by
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have intermediateFieldIndepConditionMap : Θ ^ 9 = Θ ^ 8 * Θ := pow_succ _ _
  have h8Impl : 100 * Θ ^ 8 ≤ Θ ^ 9 := by
    rw [intermediateFieldIndepConditionMap]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 8]
  have k1Impl : Θ ≤ Θ ^ 8 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have k6 : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have mvPolynomialInProof : 0 ≤ Θ ^ 6 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem maxLePow_11 {D h T₁ Q C E n : ℝ} (hh : 0 ≤ h) (hT₁ : 0 ≤ T₁) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (hAddLePow_3 : D + h ≤ T₁ + C * h * Q * (E + n ^ 2)) :
    max D 0 + h ≤ T₁ + (C + 600) * h * Q * (E + n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hMulEqMulComm : 1 ≤ Q * (E + n ^ 2) := by nlinarith
  have k : h ≤ h * (Q * (E + n ^ 2)) := by nlinarith
  have mvPolynomialInProof : 0 ≤ C * (h * (Q * (E + n ^ 2))) := mul_nonneg hC (by nlinarith)
  have e1 : C * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) := by ring
  have e2 : (C + 600) * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) + 600 * (h * (Q * (E + n ^ 2))) := by
    ring
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD]; nlinarith
  · rw [max_eq_left hD]; nlinarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.RpowNegOneLeLogIffExpLeTheory
