module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LogSqrtSqrtOneTheory

theorem cardLeSqrt_2 {d c S z Q : ℝ} (hd0Impl : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (hcSImpl : c ^ 10 ≤ S)
    (hAevalGtElim : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (hCoeffMemS : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hcSImpl
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hcSImpl)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have depCondition_6 : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have hz0Impl : 0 ≤ 7 * z := hAevalGtElim.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ hAevalGtElim hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem exceptionalLeLogHeight {S G Ls z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ Ls)
    (hBallMembership : Real.log S ≤ Ls) (monicInProof_37 : Real.log G ≤ Ls) (hLogBound_48 : Real.log Y ≤ Ls) (hY : 1 ≤ Y) (hz1Impl : 1 ≤ z)
    (hCoeffMemS : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (hlam : S ^ 40 ≤ lam) (hd0Impl : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (hAlgebraMapLeT : c ≤ Ls) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * Ls ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have logInProof_156 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hLogEqMulNonneg_34 : 0 ≤ d * Real.log Q := mul_nonneg hd0Impl logInProof_156
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have hz0Impl : 0 < z := by linarith
  have hMvPolynomialIdentity_8 : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz logInProof_156 hc0.le
  have hAlgebraMapIdentity_11 : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have hContDiffAtIdentity_5 : Real.log z ≤ Ls / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log hz0Impl hCoeffMemS
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have hLogCard : Real.log c ≤ Ls := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have hLogEqBy_61 : Real.log σ ≤ 2 * Ls := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) hAlgebraMapIdentity_11
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) hz0Impl.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have hLogEqLogNonneg_58 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogEqLogNonneg_23 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul algebraMapInProof_146.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with hAEqAdd
  have hA0Impl : 0 ≤ A := by rw [hAEqAdd, hA]; linarith
  have hMap_10 : A ≤ 5 * Ls := by rw [hAEqAdd, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have kInProof : 0 ≤ ρ := by positivity
  have hMatrixZModEqAdd : 2 ≤ σ * Ls := by
    have := mul_le_mul hσ1 hL2 (by norm_num) algebraMapInProof_146.le
    linarith
  have hExpEqMinLeRight : ρ ≤ 202 * σ * Ls := by
    have : σ * A ≤ σ * (5 * Ls) := mul_le_mul_of_nonneg_left hMap_10 algebraMapInProof_146.le
    rw [hρ]; linarith
  have algebraMapInProof_151 : ρ ^ 2 ≤ 652864 * c * z * Ls ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * Ls) ^ 2 := pow_le_pow_left₀ kInProof hExpEqMinLeRight 2
    have h2 : (202 * σ * Ls) ^ 2 = 40804 * σ ^ 2 * Ls ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * Ls ^ 2 ≤ 40804 * (16 * c * z) * Ls ^ 2 := by
      have := sq_nonneg Ls
      gcongr
    linarith
  have hOneIdentity_12 : Real.log (2 * Y ^ 2) ≤ 3 * Ls := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have hLogEqLogNonneg_130 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have hLamNonneg_2 : 0 ≤ lam := le_trans (by positivity) hlam
  have hcc : c * c ≤ Ls ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * Ls ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * Ls ^ 2) := mul_le_mul_of_nonneg_left algebraMapInProof_151 hLamNonneg_2
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * Ls ^ 2) * (3 * Ls) :=
      mul_le_mul h1 hOneIdentity_12 hLogEqLogNonneg_130 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * Ls ^ 2) * (3 * Ls)) =
        7834368 * (c * c) * (lam * z * Ls ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * Ls ^ 3) ≤ 7834368 * Ls ^ 2 * (lam * z * Ls ^ 3) := by
      have : 0 ≤ lam * z * Ls ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have h6Impl : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * Ls ^ 2) * (3 * Ls)) := by gcongr
    have h7 : 7834368 * Ls ^ 2 * (lam * z * Ls ^ 3) = 7834368 * (lam * z * Ls ^ 5) := by ring
    linarith
  have inlInr : 0 ≤ N := by linarith
  have hPowLeA : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hlam
  have frameInProof_10 : 32 ≤ Ls ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have hIntermediateFieldMembership : 32 ≤ z * Ls ^ 5 := by
    have := mul_le_mul hz1Impl frameInProof_10 (by norm_num) hz0Impl.le
    linarith
  have h8Impl : 8 * lam ≤ lam * z * Ls ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hIntermediateFieldMembership hLamNonneg_2
    have h2 : lam * (z * Ls ^ 5) = lam * z * Ls ^ 5 := by ring
    linarith
  have cardInProof_125 := mul_le_mul_of_nonneg_left hT inlInr
  have hNS := mul_le_mul_of_nonneg_left hPowLeA inlInr
  have hNDistinct := mul_le_mul_of_nonneg_left h8Impl inlInr
  have frameInProof_2 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * Ls ^ 5 = 10000000 * (N * (lam * z * Ls ^ 5)) := by ring
  have hR2Impl : N * (7834368 * (lam * z * Ls ^ 5)) = 7834368 * (N * (lam * z * Ls ^ 5)) := by ring
  have hR3 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [hR2Impl] at cardInProof_125
  rw [hR3] at hNDistinct
  have hX : 0 ≤ N * (lam * z * Ls ^ 5) := by positivity
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LogSqrtSqrtOneTheory
