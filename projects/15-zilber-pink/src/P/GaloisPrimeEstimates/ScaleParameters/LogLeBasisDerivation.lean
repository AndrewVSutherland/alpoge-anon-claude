module
public import Mathlib
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory

theorem subgroupZModLeBasisDerivation {N hZDistinct T T' β ε z Λ M DA basisDerivation_2 subgroupZMod SubmoduleMapMatrixCondition SSImpl submoduleInProof_120 UniformBoundsImpl XAImpl XB B₁ W b₁ b₂ evalTaylor_3 mapDomainEqDegree err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ hZDistinct) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hzT : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ submoduleInProof_120 + UniformBoundsImpl + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * mapDomainEqDegree)
    (hSuppLogBound : submoduleInProof_120 ≤ N * DA - N * subgroupZMod + N * hZDistinct * (Λ * (β / T') + 100 * ε * √z * M) + XAImpl)
    (hPolynomialIdentity_2 : UniformBoundsImpl ≤ N * basisDerivation_2 - N * SubmoduleMapMatrixCondition + N * hZDistinct * (Λ * (β / T') + 100 * ε * √z * M) + XB)
    (hp : b₁ - 2 * b₂ ≤ N * SSImpl + hZDistinct * N * M * err + 2 * evalTaylor_3 * Λ)
    (hY : evalTaylor_3 ≤ 10 * T ^ 4 * (hZDistinct * N)) (htwImpl : mapDomainEqDegree ≤ M * √(hZDistinct * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(hZDistinct * N)) (hEImpl : E' = (T ^ 3)⁻¹ * √(hZDistinct * N)) (hδ : δ = T'⁻¹)
    (hErrBound : err ≤ 1 / (4 * T)) (hPowBound_91 : 20 * T ^ 4 * Λ ≤ β / 2) (hX : XAImpl + XB + 2 * B₁ + W ≤ N * β / 2) :
    subgroupZMod + SubmoduleMapMatrixCondition - SSImpl ≤ DA + basisDerivation_2 + hZDistinct * (Λ * (β / T) + 300 * ε * √z * M + M / T) + hZDistinct * β := by
  have hT0Impl : 0 < T := by linarith
  have hValueNeZero_25 : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                                      linarith
  have ha : 1 ≤ hZDistinct * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ hZDistinct * N := by linarith
  set s := √(hZDistinct * N) with hs
  have hss : s * s = hZDistinct * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ hZDistinct * N := by nlinarith only [hss, hs0, ha]
  have heightLeFinrank : √(hZDistinct * N * z) = s * √z := Real.sqrt_mul ha0 z
  have hz0Impl : 0 ≤ √z := Real.sqrt_nonneg z
  have hZMembership_3 : √z ≤ T := Real.sqrt_le_iff.mpr ⟨hT0Impl.le, by nlinarith only [hzT, hT, hz]⟩
  have hcoefImpl : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, hEImpl, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * mapDomainEqDegree ≤ (2 * E + E' + 60 * δ) * (M * √(hZDistinct * N * z)) :=
    mul_le_mul_of_nonneg_left htwImpl hcoefImpl
  have relIndexInProof_2 : 60 * (s / T') ≤ 60 * ((hZDistinct * N) / T') := by
    have := div_le_div_of_nonneg_right hsa hValueNeZero_25.le
    linarith
  have cardInProof_128 : 0 ≤ M * √z := mul_nonneg hM hz0Impl
  have h2 : (2 * E + E' + 60 * δ) * (M * √(hZDistinct * N * z)) ≤
      hZDistinct * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, hEImpl, hδ, heightLeFinrank]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (hZDistinct * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (hZDistinct * N) + 60 * ((hZDistinct * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) cardInProof_128
      _ = hZDistinct * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have hPowEqLeMulOfOneLeLeft_6 : 2 * evalTaylor_3 * Λ ≤ hZDistinct * N * (β / 2) := by
    have h3 : 2 * evalTaylor_3 * Λ ≤ 2 * (10 * T ^ 4 * (hZDistinct * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (hZDistinct * N)) * Λ = hZDistinct * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : hZDistinct * N * (20 * T ^ 4 * Λ) ≤ hZDistinct * N * (β / 2) := mul_le_mul_of_nonneg_left hPowBound_91 ha0
    linarith
  have hMulMemO : N * β / 2 ≤ hZDistinct * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (subgroupZMod + SubmoduleMapMatrixCondition - SSImpl) ≤ N * (DA + basisDerivation_2) + N * hZDistinct * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + hZDistinct * N * β := by
    have coeApply : hZDistinct * N * M * err = N * hZDistinct * (M * err) := by ring
    have hM2 : hZDistinct * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * hZDistinct * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hexpImpl : N * hZDistinct * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * hZDistinct * (Λ * (β / T') + 100 * ε * √z * M)) + N * hZDistinct * (M * err) +
          N * hZDistinct * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : hZDistinct * N * β = hZDistinct * N * (β / 2) + hZDistinct * N * (β / 2) := by ring
    rw [hexpImpl, hnb]
    linarith [h0, hSuppLogBound, hPolynomialIdentity_2, hp, h1, h2, hPowEqLeMulOfOneLeLeft_6, hX, hMulMemO, coeApply, hM2]
  have hbrImpl : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have hTT : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have hq1Impl : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have hMDivisibility : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul hZMembership_3 this (by positivity) hT0Impl.le
        _ = 1 / (4 * T) := by rw [hMDivisibility]; field_simp
    have hq2Impl : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hZMembership_3 (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have hSqrtEqLeTrans : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have e3Impl : M / T = M * (1 / T) := by ring
    rw [e2, e3Impl]
    linarith
  have inlInr : 0 < N := by linarith
  have hfin : N * (subgroupZMod + SubmoduleMapMatrixCondition - SSImpl) ≤ N * (DA + basisDerivation_2 + hZDistinct * (Λ * (β / T) + 300 * ε * √z * M + M / T) + hZDistinct * β) := by
    have := mul_le_mul_of_nonneg_left hbrImpl (by positivity : (0 : ℝ) ≤ N * hZDistinct)
    linarith
  exact le_of_mul_le_mul_left hfin inlInr

theorem logLeMul_21 {T T' N R β G G₁ hZDistinct z r : ℝ} {mvPolynomialBound c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ mvPolynomialBound + 1) (hR : 1 ≤ R) (houseCoeff : R ^ c ≤ β) (isPreconnectedInProof_12 : T ^ c ≤ β)
    (hc : 200 * (mvPolynomialBound + 3) * (mvPolynomialBound + 3) ≤ c) (hG0Impl : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (hLogNonneg_3 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (hn0Impl : 0 ≤ hZDistinct) (hn : hZDistinct ≤ T)
    (hz0Impl : 0 ≤ z) (hzT : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ mvPolynomialBound + (N * R * T' * Real.log (β * G)) ^ mvPolynomialBound +
        2 * (r * (2000 * (√(hZDistinct * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (mvPolynomialBound + 2) * Real.log (100 * (N * R * T') ^ (mvPolynomialBound + 2) / T'⁻¹) ≤ N * β / 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof_3 : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hHTIdentity : T ≤ T' := by rw [hT']; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hScEqHT : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have realInProof_33 : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have hErr_4 : T' ≤ Q := by rw [hQ]; nlinarith only [realInProof_33, hScEqHT]
  have idealAbsNorm_17 : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, hScEqHT, realInProof_33]
  have hQ1Impl : 1 ≤ Q := by linarith
  have hAevalGtElim : 0 ≤ Q := by linarith
  set m := 3 * mvPolynomialBound + 5 with hm
  have hpowImpl : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ hQ1Impl hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ mvPolynomialBound ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [hHTIdentity, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul hErr_4 hErr_4 (by linarith) hAevalGtElim
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 hAevalGtElim
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 hAevalGtElim
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ mvPolynomialBound ≤ (Q ^ 3) ^ mvPolynomialBound := pow_le_pow_left₀ (by positivity) hb mvPolynomialBound
      _ = Q ^ (3 * mvPolynomialBound) := by rw [← pow_mul]
      _ ≤ Q ^ m := hpowImpl _ (by omega)
  have eqvInProof_52 := hX G₁ hLogNonneg_3 hG₁
  have hXB := hX G hG0Impl hG
  have hB : 2 * (r * (2000 * (√(hZDistinct * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ hZDistinct * N * z := by positivity
    have hsq : √(hZDistinct * N * z) ≤ hZDistinct * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : hZDistinct * z ≤ T ^ 2 := by nlinarith
    have h1 : hZDistinct * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(hZDistinct * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(hZDistinct * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(hZDistinct * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (coefficientNormInProof_3.trans hErr_4) idealAbsNorm_17 (by linarith) hAevalGtElim
    have h6Impl : Q * Q ≤ Q ^ m := by rw [← sq]; exact hpowImpl 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (mvPolynomialBound + 2) * Real.log (100 * Q ^ (mvPolynomialBound + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (mvPolynomialBound + 2) / T'⁻¹) ≤ 100 * Q ^ (mvPolynomialBound + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (mvPolynomialBound + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (mvPolynomialBound + 2) * T') ≤ 100 * Q ^ (mvPolynomialBound + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (mvPolynomialBound + 2) * Q := mul_le_mul_of_nonneg_left hErr_4 (by positivity)
        _ = 100 * Q ^ (mvPolynomialBound + 3) := by ring
    calc 10 ^ 6 * Q ^ (mvPolynomialBound + 2) * Real.log (100 * Q ^ (mvPolynomialBound + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (mvPolynomialBound + 2) * (100 * Q ^ (mvPolynomialBound + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * mvPolynomialBound + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (hpowImpl _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * mvPolynomialBound + 20) := by
    have h1 : Q ≤ (T' ^ mvPolynomialBound + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ mvPolynomialBound + 1) * R * T' ≤ 2 * R * T' ^ (mvPolynomialBound + 1) := by
      have : 1 ≤ T' ^ mvPolynomialBound := one_le_pow₀ hScEqHT
      have e : 2 * R * T' ^ (mvPolynomialBound + 1) = (T' ^ mvPolynomialBound + T' ^ mvPolynomialBound) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (mvPolynomialBound + 1) = T ^ (20 * mvPolynomialBound + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * mvPolynomialBound + 20) * m with ha
  have isMaximalInProof_12 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * mvPolynomialBound + 20)) ^ m := pow_le_pow_left₀ hAevalGtElim hQb m
    have h2 : (2 * R * T ^ (20 * mvPolynomialBound + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * mvPolynomialBound + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * mvPolynomialBound + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * mvPolynomialBound + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * mvPolynomialBound + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * mvPolynomialBound + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have hBBound_7 : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ coefficientNormInProof hab.1).trans isPreconnectedInProof_12) ((pow_le_pow_right₀ hR hab.2).trans houseCoeff)
      (by positivity) (le_trans (by positivity) isPreconnectedInProof_12)
  have filterInProof_54 : 0 ≤ β := le_trans (by positivity) isPreconnectedInProof_12
  have hBallEqAddSubCancelLeft : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) filterInProof_54 two_ne_zero).mp hBBound_7
  have hPolynomialDistinct_8 : 0 ≤ Q ^ m := by positivity
  have hMulMemO : β ≤ N * β := le_mul_of_one_le_left filterInProof_54 hN1
  linarith

theorem logLeBasisDerivation {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N mvPolynomialBound c : ℕ}
    {gAImpl gBImpl s : σ → Nat.Primes → ℝ} {valuationSubringInProof_6 : Nat.Primes → ℝ}
    {T T' β ε z R DA basisDerivation_2 r b₁ b₂ mapDomainEqDegree evalTaylor_3 : ℝ} {sc' scInProof_3 : UltrafilterTendstoAtTopRepData}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (cardInProof_125 : T' ^ mvPolynomialBound ≤ N) (hN2 : (N : ℝ) ≤ T' ^ mvPolynomialBound + 1) (hR : 1 ≤ R)
    (houseCoeff : R ^ c ≤ β) (isPreconnectedInProof_12 : T ^ c ≤ β) (hc : 200 * (mvPolynomialBound + 3) * (mvPolynomialBound + 3) ≤ c)
    (hAddBound_15 : 1 ≤ β) (hLogBound_52 : Real.log β ≤ T) (hScIdentity_6 : sc'.T = T') (hEqInProof_67 : scInProof_3.T = T')
    (cardInProof_130 : (Fintype.card σ : ℝ) ≤ T) (hz0Impl : 0 ≤ z) (hzT : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (hValuationSubringNonneg_2 : ∀ P, 0 ≤ valuationSubringInProof_6 P)
    (h0 : 0 ≤ N * (DA - ∑ P ∈ Ps, Real.log P * ∑ α, (gAImpl α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scInProof_3.G)) ^ mvPolynomialBound +
      (N * (basisDerivation_2 - ∑ P ∈ Ps, Real.log P * ∑ α, (gBImpl α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ mvPolynomialBound) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (mvPolynomialBound + 2) * Real.log (100 * (N * R * T') ^ (mvPolynomialBound + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * mapDomainEqDegree)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ kkImpl : σ × Fin N, s kkImpl.1 P * Real.log P + valuationSubringInProof_6 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * evalTaylor_3))
    (hY : evalTaylor_3 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (hErrBound : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (finrankInProof_24 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (htwImpl : mapDomainEqDegree ≤ ∑ P ∈ Ps, Real.log P * (valuationSubringInProof_6 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (gAImpl α P + gBImpl α P - s α P * Real.log P) ≤
      DA + basisDerivation_2 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * valuationSubringInProof_6 P * Real.sqrt z + valuationSubringInProof_6 P / T) + Fintype.card σ * β := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hScEqHT : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ coefficientNormInProof
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hScEqHT) cardInProof_125
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPowEqBy_306 : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have memComplSingletonIff_4 : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right memComplSingletonIff_4 (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) isPreconnectedInProof_12
  have hLogNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => hLogNonneg P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P := Finset.sum_nonneg fun P _ => mul_nonneg (hLogNonneg P) (hValuationSubringNonneg_2 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hRangeEqInfinitePlace_2 : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * valuationSubringInProof_6 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have hSuppLogBound : (N : ℝ) * (DA - ∑ P ∈ Ps, Real.log P * ∑ α, (gAImpl α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scInProof_3.G)) ^ mvPolynomialBound ≤
      N * DA - N * ∑ P ∈ Ps, Real.log P * ∑ α, gAImpl α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) + (N * R * T' * Real.log (β * scInProof_3.G)) ^ mvPolynomialBound := by
    rw [hRangeEqInfinitePlace_2 gAImpl]; ring_nf; exact le_rfl
  have hPolynomialIdentity_2 : (N : ℝ) * (basisDerivation_2 - ∑ P ∈ Ps, Real.log P * ∑ α, (gBImpl α P - β / T' - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ mvPolynomialBound ≤
      N * basisDerivation_2 - N * ∑ P ∈ Ps, Real.log P * ∑ α, gBImpl α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) + (N * R * T' * Real.log (β * sc'.G)) ^ mvPolynomialBound := by
    rw [hRangeEqInfinitePlace_2 gBImpl]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * evalTaylor_3 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have hkkImpl : ∀ P : Nat.Primes, ∑ kkImpl : σ × Fin N, s kkImpl.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ kkImpl : σ × Fin N, s kkImpl.1 P * Real.log P + valuationSubringInProof_6 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * evalTaylor_3)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * valuationSubringInProof_6 P) + 2 * evalTaylor_3 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hkkImpl P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have hLogEqBy_54 : mapDomainEqDegree ≤ (∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans htwImpl (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hPowBound_91 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := finrankInProof_24
    have hc7 : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le mvPolynomialBound]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ coefficientNormInProof hc7) isPreconnectedInProof_12
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have h6Impl : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [h6Impl, hT]
    linarith
  have hBaseMembership : ∀ scInProof : UltrafilterTendstoAtTopRepData, scInProof.T = T' → 0 ≤ Real.log (β * scInProof.G) ∧ Real.log (β * scInProof.G) ≤ 2 * T' := by
    intro scInProof hs
    have hG1Impl : 1 ≤ scInProof.G := by linarith [scInProof.tEqLeSelfPowLe, scInProof.maxBound]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le hAddBound_15 hG1Impl), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : scInProof.e ≤ 1 := le_trans scInProof.addLeLog (by rw [div_le_one (by linarith [scInProof.tEqLeSelfPowLe])]; linarith [scInProof.tEqLeSelfPowLe])
    have logSc : Real.log scInProof.G ≤ Real.log (scInProof.G / scInProof.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) scInProof.valuePos he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith [scInProof.logBound_69]
  have hX := logLeMul_21 (N := (N : ℝ)) (hZDistinct := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR houseCoeff isPreconnectedInProof_12 hc (hBaseMembership sc' hScIdentity_6).1
    (hBaseMembership sc' hScIdentity_6).2 (hBaseMembership scInProof_3 hEqInProof_67).1 (hBaseMembership scInProof_3 hEqInProof_67).2 (by positivity) cardInProof_130 hz0Impl hzT (by linarith) hr
  have hfin := subgroupZModLeBasisDerivation hN hn hT hPowEqBy_306 hε hz0Impl hzT hΛ hM hβ h0 hSuppLogBound hPolynomialIdentity_2 hp' hY hLogEqBy_54 rfl rfl rfl
    hErrBound hPowBound_91 hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (gAImpl α P + gBImpl α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, gAImpl α P + ∑ P ∈ Ps, Real.log P * ∑ α, gBImpl α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have eRImpl : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * valuationSubringInProof_6 P * Real.sqrt z + valuationSubringInProof_6 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) +
        (∑ P ∈ Ps, Real.log P * valuationSubringInProof_6 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * valuationSubringInProof_6 P * Real.sqrt z + valuationSubringInProof_6 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * valuationSubringInProof_6 P) +
            Real.log P * valuationSubringInProof_6 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, eRImpl]
  exact hfin

end ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory
