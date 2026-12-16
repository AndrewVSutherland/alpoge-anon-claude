module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory

theorem algebraMapLeM {T β Y algebraMapInProof q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (hOneLeC_2 : 1 ≤ algebraMapInProof) (hAlgebraMapLeT : algebraMapInProof ≤ T) (hq1Impl : 1 ≤ q) (hq : q ≤ T) (hd1Impl : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← hBdefImpl] at hM
  have hTB : T ≤ B := by rw [hBdefImpl]; nlinarith
  have expInProof_153 : β ≤ B := by rw [hBdefImpl]; nlinarith
  have hLeTransIdentity_49 : 100 ≤ B := le_trans hT hTB
  have hB1 : 1 ≤ B := by linarith
  have hAlgebraMapEqMulMem_2 : algebraMapInProof ≤ B := hAlgebraMapLeT.trans hTB
  have coeffInProof_55 : q ≤ B := hq.trans hTB
  have hdB : d ≤ B := hd.trans hTB
  have idealAbsNorm_16 : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have h8Impl : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have hSqrtBound_2 : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hF1Impl : T * ((T ^ 20) ^ c₁ * (algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have hFibIdentity_2 : (T * ((T ^ 20) ^ c₁ * (algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) hF1Impl _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have logInProof_149 : β * T ^ 20 ≤ B ^ 20 := by
    rw [hBdefImpl, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have hMap_2 : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have hmapSpan : algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : algebraMapInProof ^ 4 * (algebraMapInProof ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have hexpImpl : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
