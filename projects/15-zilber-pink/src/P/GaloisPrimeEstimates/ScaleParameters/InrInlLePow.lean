module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem UltrafilterTendstoAtTopRepData.logBound_36 (sc : UltrafilterTendstoAtTopRepData) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNeInProof
    have h1 := sc.ω.expLeAdd
    rw [Finset.not_nonempty_iff_eq_empty.1 hNeInProof, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.naturalInProof P hP) (sc.existsComputableEffectiveCase P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.hLogLeT
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem logBoundCoefficientNorm {C : ℕ} (hC : ∀ (w : PairMemDomUpperData) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : TotalDegreeRegularCondition) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.LowStepFtopData (lam ^ C) Y → ω.ValFrameCondition Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω q n (elimEqMatrix j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (hW : SubringOrderExponentTestData c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (hLogLePow_13 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n (elimEqMatrix (j + 1) (g.tendstoGtElimDistinct i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, expInProof_150, hβ, hlo, hΛ, -, consValFinOne, -⟩ := hW
  obtain ⟨h7, hLLeY, hLogBound_39⟩ := sc.logBound_36
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have filterInProof_54 := g.hValuePos
  have hη := g.hValuePos_2
  have hcCImpl : C ≤ c := by nlinarith
  have hDetNeZero : k * C ≤ c := by omega
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with hlam
  have hLamLeOne : g.β ≤ lam := le_mul_of_one_le_right filterInProof_54.le (Real.one_le_exp (by positivity))
  have hLamEqLeSelfPow : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) expInProof_150) filterInProof_54.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have hT2Impl : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
  have hLamEqBy_9 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ coefficientNormInProof hDetNeZero) (le_trans hβ hLamLeOne)
  have hNormNeNe : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) hLamEqLeSelfPow C) (pow_le_pow_right₀ logInProof_149 hcCImpl)
  have hexpImpl : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.hLe_3])
    have h2 := g.hLe_3
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [hlam, mul_assoc, ← Real.exp_add]; ring_nf
  have hLamNonneg_2 : 0 < lam := by positivity
  have hLogBound_37 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    nlinarith [sc.hLogLeT]
  have J := hC w (sc.T ^ k) hT2Impl sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans hLogBound_39 (le_self_pow₀ coefficientNormInProof (by omega))) j.2 hLamEqBy_9 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right hLamNonneg_2 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans hNormNeNe hlo) (sc.existsComputableEffectiveCase P hP).1, (sc.existsComputableEffectiveCase P hP).2⟩)
    (fun P hP => ⟨(consValFinOne P hP).1, le_trans (consValFinOne P hP).2 (by
      have hY0Impl : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hY0Impl
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hDetNeZero)
      linarith)⟩)
    (le_trans hLogBound_37 (le_self_pow₀ coefficientNormInProof (by omega)))
    (le_trans hNormNeNe hΛ)
    (le_trans (mul_le_mul_of_nonneg_left hNormNeNe (by positivity)) hq)
    (le_trans hLogLePow_13 (Real.exp_le_exp.2 (le_self_pow₀ coefficientNormInProof (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J le_rfl (mul_le_mul_of_nonneg_right hLamEqLeSelfPow (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem addLeLog_8 {T X R₀ β inrInl K n : ℝ} (hT : 100 ≤ T) (hX : inrInl * T ^ 3 = X) (isPreconnectedInProof_12 : 1 ≤ inrInl) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + inrInl⁻¹ / 10 ≤ 7 / 10 * inrInl⁻¹ ∧
    (K * n + 1) * X⁻¹ + inrInl⁻¹ / 10 ≤ inrInl⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have hClosedBallMembership : 0 < X := by rw [← hX]; positivity
  have singleInProof_50 : X⁻¹ = inrInl⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * inrInl⁻¹ := by
    rw [singleInProof_50]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (inrInl⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * inrInl⁻¹ := by ring
      _ ≤ 1 / 50 * inrInl⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have differentiableOnEqExp : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have hLe_56 : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have hR2Impl : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 hR2Impl (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have a4Impl : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have e3Impl : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < inrInl⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < inrInl⁻¹ := by positivity
    nlinarith

theorem inrInlBound {T inrInl : ℝ} (hT : 100 ≤ T) (isPreconnectedInProof_12 : 1 ≤ inrInl) :
    4 * toFunToLex (2 * (inrInl ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * inrInl⁻¹ := by
  have hy0 : 0 < inrInl⁻¹ := by positivity
  have hy1 : inrInl⁻¹ ≤ 1 := inv_le_one_of_one_le₀ isPreconnectedInProof_12
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have logNumberField_3 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := inrInl⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (inrInl ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have hy4Impl : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have hPowIdentity_10 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with htdef
  have ht0Impl : 0 < t := by positivity
  have ht1Impl : t ≤ 1 := by
    have b1Impl : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul hy4Impl hPowIdentity_10 (by positivity) (by positivity)
    have b2Impl : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [htdef]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0Impl ht1Impl (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [htdef]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [htdef]; ring, logNumberField_3, mul_one]
  have hinImpl : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul hy4Impl hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold toFunToLex
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt hinImpl
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem inrInlLePow {T X R₀ β inrInl N S B : ℝ} (hT : 100 ≤ T) (hX : inrInl * T ^ 3 = X) (isPreconnectedInProof_12 : 1 ≤ inrInl) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (inrInl⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hInrInlEqBy : inrInl ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof)
  have hdivImpl : 8 * S * N ^ 3 * B / (inrInl⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * inrInl ^ 3) := by
    have : inrInl ≠ 0 := by positivity
    field_simp; ring
  rw [hdivImpl]
  have h1 : 8 * S * N ^ 3 * B * (1000 * inrInl ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have hClosedBallMembership : 0 ≤ X := by rw [← hX]; positivity
    have hR0Impl : 0 ≤ R₀ := by linarith
    have filterInProof_54 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have hClosedBallMembership : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end ZeroFreeHalfPlane
