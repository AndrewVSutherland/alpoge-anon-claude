module

public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

@[expose] public section

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory.NegMulLogDefHe'0Theory

open ZeroFreeHalfPlane

theorem mulLePow_114 {v p T : ℝ} (hv0Impl : 0 < v) (hvImpl : v ≤ 1 / 10) (hTvImpl : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : binEntropyBound p (4 * T) ≤ 4 * v ^ 9 := by
  have hPowEqPowPos_17 : 0 < v ^ 20 := pow_pos hv0Impl 20
  have hv1 : v ≤ 1 := by linarith
  have memComplSingletonIff : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one hv0Impl.le hv1 (by norm_num)
  have memComplSingletonIff_4 : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one hv0Impl.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have hBinEntropy_2 : 0 < p₀ := by positivity
  have hBinEntropy_3 : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans hBinEntropy_3⟩ ⟨hBinEntropy_2.le, hBinEntropy_3⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := ZeroFreeHalfPlane.logLeX (by linarith)
  have submoduleDep_17 : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have hLogEqLogNatCastNonneg : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hv0Impl); linarith
  have differentiableOnEqExp : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ hPowEqPowPos_17 (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 hBinEntropy_2) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have hvv : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ hv0Impl.ne', mul_one]
  have memComplSingletonIff_6 : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos hv0Impl 18; nlinarith
  have htermImpl : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left differentiableOnEqExp hBinEntropy_2.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [hvv]; linarith
  have hT0Impl : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos hv0Impl 2]
  have hvT : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, hTvImpl, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [hvT]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have hPowIdentity_773 : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold binEntropyBound
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem addLeMul_23 {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (hValueNonneg_50 : 0 ≤ τ₀) (isSymmInProof_32 : τ₀ ≤ (T ^ 10)⁻¹) (inlInProof_57 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (heImpl : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (hH0 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * binEntropyBound (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * binEntropyBound (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with hvdef
  have hsTImpl : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hv0Impl : 0 < v := inv_pos.2 (by linarith)
  have hvImpl : v ≤ 1 / 10 := by rw [hvdef, one_div]; exact inv_anti₀ (by norm_num) hsTImpl
  have hv2Impl : v ^ 2 = T⁻¹ := by rw [hvdef, inv_pow, Real.sq_sqrt (by linarith)]
  have hTvImpl : T * v ^ 2 = 1 := by rw [hv2Impl]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, hv2Impl, inv_pow]
  have hPowEqTransEq : τ₀ ≤ v ^ 20 := isSymmInProof_32.trans_eq (hTi 10)
  have hMulIdentity_12 : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have hov : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have hPowEqBy_287 : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have hPowIdentity_637 : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at heImpl
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ hv0Impl.le hvImpl 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have zModCastHom_3 : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [zModCastHom_3]; have := pow_pos hv0Impl 20; nlinarith
    linarith
  have hf := mulLePow_114 hv0Impl hvImpl hTvImpl (by positivity) hp
  have rEqZero : 0 ≤ binEntropyBound (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * binEntropyBound (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have hLogEqBy_92 : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one hv0Impl.le (by linarith) (by norm_num)
  have hEle : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have realInProof_43 : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, hv2Impl, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have hPowEqOneLePow_12 : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ hv0Impl.ne', mul_one]
  have hMonoIdentity_2 : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul hEle realInProof_43 (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [hPowEqOneLePow_12]
  have hPowIdentity_422 : v ^ 2 ≤ 1 / 100 := by nlinarith
  have hPowEqBy_663 : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos hv0Impl 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have hSumMemSupport : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have hcoordEach_2 : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← hv2Impl]; ring
  rw [hcoordEach_2]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos hv0Impl 2
    nlinarith
  have hMaxBound_4 : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ hv0Impl.le hvImpl 7
    have hPowEqLeTrans_47 : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos hv0Impl 2
    rw [hPowEqLeTrans_47]; norm_num at h7 ⊢; nlinarith
  linarith

theorem addLePow_63 {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (hValueNonneg_50 : 0 ≤ τ₀)
    (isSymmInProof_32 : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (heImpl : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (hH0 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * binEntropyBound (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * binEntropyBound (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with hvdef
  have hsTImpl : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hv0Impl : 0 < v := inv_pos.2 (by linarith)
  have hvImpl : v ≤ 1 / 10 := by rw [hvdef, one_div]; exact inv_anti₀ (by norm_num) hsTImpl
  have hv1 : v ≤ 1 := by linarith
  have hv2Impl : v ^ 2 = T⁻¹ := by rw [hvdef, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, hv2Impl, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have hA0Impl : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ hv0Impl.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have hov : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have hPowEqBy_287 : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact heImpl.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with hSpanIdentity
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [hSpanIdentity]; linarith [isSymmInProof_32.trans_eq hj, hτ.trans_eq hj]
  have hPowEqOneLePow_6 : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ hv0Impl.le hvImpl 8; norm_num at this ⊢; linarith
  have hPowIdentity_637 : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ hv0Impl.le hvImpl 10; norm_num at this ⊢; linarith
  have frameInProof_4 : A ^ 4 ≤ 1 := pow_le_one₀ hA0Impl.le hA1
  have tailInProof_5 : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one hA0Impl.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul frameInProof_4 hPowIdentity_637 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul frameInProof_4 hPowEqOneLePow_6 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul frameInProof_4 hPowIdentity_637 (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have hspImpl : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have submoduleDep_17 : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := ZeroFreeHalfPlane.logLeMul_5 hp0
    have h2 := ZeroFreeHalfPlane.logLeX hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have hvT : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [hv2Impl, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [hvT]
  have hCardEqBy : binEntropyBound p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold binEntropyBound
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have rEqZero : 0 ≤ binEntropyBound p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * binEntropyBound p (4 * T)) with hE
  have hPowEqOneLeMulOfOneLeOfOneLe : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left hvImpl (by positivity)
      _ = _ := by ring
  have hEle : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have realInProof_43 : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, hv2Impl, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have hMonoIdentity_2 : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul hEle realInProof_43 (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ hv0Impl.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have hSumMemSupport : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have isPreconnectedInProof_12 : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [isPreconnectedInProof_12]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one hA0Impl.le hA1 (by norm_num)
  have hPowEqInvMulCancel_2 : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ hv0Impl.le hvImpl 5; norm_num at this ⊢; linarith
  have hPowIdentity_422 : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hv0Impl.le hvImpl 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 hPowEqInvMulCancel_2 (by positivity) hA0Impl.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left hPowIdentity_422 hA0Impl.le
  norm_num at hb1 hb2
  linarith

end ArtinLSeries.InvAntiPowLeOfLeOneTheory.NegMulLogDefHe'0Theory
