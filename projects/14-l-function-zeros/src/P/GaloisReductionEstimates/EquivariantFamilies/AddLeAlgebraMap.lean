module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory

theorem algebraMapBound_18 {T algebraMapInProof R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ algebraMapInProof) (hcTImpl : algebraMapInProof ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (hMulLeT_3 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (algebraMapInProof * R + 2 * δ)) :
    nb * (algebraMapInProof * R * Real.log (2 * R / δ)) + nb * (algebraMapInProof * S * Real.log (2 * S / δ)) ≤ algebraMapInProof * T ^ 3 := by
  have hT0Impl : 0 < T := by linarith
  have hValueNonneg : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ algebraMapInProof := by linarith
  have hNbNonneg : 0 ≤ nb := by linarith
  have hNbLeT : nb ≤ T := by nlinarith
  have hAlgebraMapEqLeTrans : algebraMapInProof ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hcTImpl
  have hTBound_4 : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have hCardEqBy_74 : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right hNbLeT hValueNonneg.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ algebraMapInProof * R := by nlinarith
    have h2 : algebraMapInProof * R ≤ nb * (algebraMapInProof * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * algebraMapInProof * T := by
    rw [hS]
    have h1 : nb * (algebraMapInProof * R) ≤ algebraMapInProof * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have hAddNeZero_3 : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hValueNonneg]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have hLogLePow_15 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) hValueNonneg.le)
  have hLogEqLogNonneg_104 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg hAddNeZero_3
  have hL0Impl : 0 ≤ Real.log (2 * S / δ) := le_trans hLogEqLogNonneg_104 hLogLePow_15
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ hValueNonneg]
    have h4 : 4 * algebraMapInProof ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, hTBound_4, mul_one]
    rw [e]
    nlinarith
  have hLogIdentity_35 : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have hSqrtEqMulNonneg : 0 < √T := Real.sqrt_pos.mpr hT0Impl
  have hLogBound_37 : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt hT0Impl.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos hSqrtEqMulNonneg
    linarith
  have hOrderBound : 40 * algebraMapInProof ≤ √T := by
    rw [Real.le_sqrt (by positivity) hT0Impl.le]
    have h8Impl : (1600 : ℝ) ≤ algebraMapInProof ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ algebraMapInProof ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : algebraMapInProof ^ 10 = algebraMapInProof ^ 2 * algebraMapInProof ^ 8 := by ring
    nlinarith [sq_nonneg algebraMapInProof]
  have frameInProof_19 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (algebraMapInProof * R * Real.log (2 * R / δ)) ≤ nb * (algebraMapInProof * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) hLogLePow_15 hLogEqLogNonneg_104
      (by positivity)) hNbNonneg
  have hB : nb * (algebraMapInProof * S * Real.log (2 * S / δ)) ≤ T * (algebraMapInProof * (2 * algebraMapInProof * T) * (10 * √T)) :=
    mul_le_mul hNbLeT (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) frameInProof_19 hL0Impl (by positivity))
      (by positivity) hT0Impl.le
  have hMulEqMulSelfSqrt_2 : √T * √T = T := Real.mul_self_sqrt hT0Impl.le
  have hC : 2 * (T * (algebraMapInProof * (2 * algebraMapInProof * T) * (10 * √T))) ≤ algebraMapInProof * T ^ 3 := by
    have e : 2 * (T * (algebraMapInProof * (2 * algebraMapInProof * T) * (10 * √T))) = algebraMapInProof * T ^ 2 * ((40 * algebraMapInProof) * √T) := by ring
    rw [e]
    have h1 : (40 * algebraMapInProof) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right hOrderBound hSqrtEqMulNonneg.le
    rw [hMulEqMulSelfSqrt_2] at h1
    have : algebraMapInProof * T ^ 2 * ((40 * algebraMapInProof) * √T) ≤ algebraMapInProof * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem addLeAlgebraMap {T algebraMapInProof ε K nb δ S2Impl : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ algebraMapInProof) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hNbNonneg : 0 ≤ nb) (hNbLeT : nb ≤ T) (hδ : δ = 1 / T ^ 2) (hValueNonneg_28 : 0 ≤ S2Impl)
    (hS2 : S2Impl ≤ 2 * (algebraMapInProof + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √S2Impl + nb * δ + 4 * nb * δ ≤ 4 * algebraMapInProof * (ε + 1 / T) * √K := by
  have hT0Impl : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have ht0Impl : 0 < t := by positivity
  have ht1Impl : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hOneIdentity_18 : δ = t ^ 2 := by rw [hδ, ht]; ring
  have hMulEqBy_175 : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one hT0Impl]; exact hNbLeT
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have hPowEqSqSqrt_3 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hCardEqBy_74 : nb * δ ≤ t := by
    rw [hOneIdentity_18]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have hPowEqBy_790 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [hOneIdentity_18]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos ht0Impl 3]
  have hsq : √S2Impl ≤ 2 * algebraMapInProof * ε * √K + 2 * t := by
    have hbnd : S2Impl ≤ (2 * algebraMapInProof * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * algebraMapInProof * ε * √K + 2 * t) ^ 2 =
          4 * algebraMapInProof ^ 2 * ε ^ 2 * √K ^ 2 + 8 * algebraMapInProof * ε * √K * t + 4 * t ^ 2 := by ring
      rw [hPowEqSqSqrt_3] at e
      rw [e]
      have h1 : 2 * (algebraMapInProof + 1) ^ 2 * ε ^ 2 * K ≤ 4 * algebraMapInProof ^ 2 * ε ^ 2 * K := by
        have : 2 * (algebraMapInProof + 1) ^ 2 ≤ 4 * algebraMapInProof ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * algebraMapInProof * ε * √K * t := by positivity
      linarith
    calc √S2Impl ≤ √((2 * algebraMapInProof * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt hbnd
      _ = 2 * algebraMapInProof * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * algebraMapInProof * ε * √K + 7 * t ≤ 4 * algebraMapInProof * (ε + t) * √K := by
    have e : 4 * algebraMapInProof * (ε + t) * √K = 4 * algebraMapInProof * ε * √K + 4 * algebraMapInProof * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * algebraMapInProof * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * algebraMapInProof * √K * t := by
      have : (7 : ℝ) ≤ 4 * algebraMapInProof * √K := by nlinarith
      nlinarith
    linarith
  linarith

end ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory
