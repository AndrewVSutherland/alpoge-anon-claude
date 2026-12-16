module
public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

theorem addEqLog (c : ℕ) (q₀ : Nat.Primes) {n n₁ k : ℕ} {T τ Y β : ℝ} (hn : n ≤ n₁)
    (hT : (n : ℝ) + 2 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hβ : 1 ≤ β) (hArithmeticActionMemSubmodule : β⁻¹ ≤ τ)
    (hY : 1 ≤ Y) (hlowImpl : Y ^ n₁ * (β * T) ^ (10 * (c + 5) * (n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k)
    (hupImpl : ((q₀ : ℕ) : ℝ) ^ (2 * k * (n₁ + 2)) ≤ Real.exp T) :
    ∃ b b₀ b₁ : ℕ, 1 ≤ b ∧ 2 * b * n ≤ b₁ ∧ b₁ + 2 * b * n + b ≤ b₀ ∧ 2 * b * n + n + 4 * b ≤ b₀ ∧
      2 * b * n + b₀ = k ∧ T ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b ∧ 8 * ((n : ℝ) + 1) / ((q₀ : ℕ) : ℝ) ^ b ≤ τ ∧
      32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ τ * ((q₀ : ℕ) : ℝ) ^ b₁ ∧ Y ^ n₁ * (β * T) ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b₁ ∧
      ((n : ℝ) + 2) * (2 * b * n + b + b₀ + b₁) * Real.log (q₀ : ℕ) ≤ T := by
  classical
  set q : ℝ := ((q₀ : ℕ) : ℝ) with rangePolynomial_2
  set B : ℝ := β * T with hBdefImpl
  have hq2Impl : (2 : ℝ) ≤ q := by
    have h := q₀.2.two_le
    rw [rangePolynomial_2]
    exact_mod_cast h
  have hq1Impl : (1 : ℝ) < q := by linarith
  have hq0Impl : (0 : ℝ) < q := by linarith
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hT2Impl : (2 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have filterInProof_54 : (0 : ℝ) < β := by linarith
  have hTB : T ≤ B := le_mul_of_one_le_left hT0Impl.le hβ
  have hB2 : (2 : ℝ) ≤ B := le_trans hT2Impl hTB
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have coeffInProof_55 : q ≤ B := le_trans hq₀ hTB
  have hAlgebraMapIdentity_9 : 1 ≤ τ * β := by
    have h := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at h
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y ^ n₁ := one_le_pow₀ hY
  obtain ⟨b, hb, hSubEqMultiset⟩ : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b ∧ ∀ m < b, ¬ B ^ (c + 4) ≤ q ^ m := by
    have hex : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (B ^ (c + 4)) hq1Impl
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h, pow_zero] at hb
      have h1 : (2 : ℝ) ^ (c + 4) ≤ B ^ (c + 4) := pow_le_pow_left₀ (by norm_num) hB2 _
      have h2 : (1 : ℝ) < 2 ^ (c + 4) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    · exact h
  have hPowEqBy_18 : q ^ b ≤ B ^ (c + 5) := by
    have hlt : q ^ (b - 1) < B ^ (c + 4) := not_le.mp (hSubEqMultiset (b - 1) (by omega))
    have hsplit : q ^ b = q ^ (b - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsplit, pow_succ]
    exact mul_le_mul hlt.le coeffInProof_55 hq0Impl.le (by positivity)
  obtain ⟨b₁', hAddEqLeMaxRight, hPowLePowIffRight⟩ : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b ∧
      ∀ m < b, ¬ Y ^ n₁ * B ^ (c + 6) ≤ q ^ m := by
    have hex : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (Y ^ n₁ * B ^ (c + 6)) hq1Impl
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hX₁ : (1 : ℝ) ≤ Y ^ n₁ * B ^ (c + 6) := one_le_mul_of_one_le_of_one_le hHahnSeriesIdentity (one_le_pow₀ hB1)
  have hPowEqBy_576 : q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := by
    rcases Nat.eq_zero_or_pos b₁' with h | h
    · rw [h, pow_zero]
      nlinarith
    · have hlt : q ^ (b₁' - 1) < Y ^ n₁ * B ^ (c + 6) := not_le.mp (hPowLePowIffRight (b₁' - 1) (by omega))
      have hsplit : q ^ b₁' = q * q ^ (b₁' - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hlt.le hq0Impl.le
  set b₁ := max b₁' (2 * b * n) with toSynInProof
  have hPowEqBy_400 : q ^ b₁ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) := by
    have hpowImpl : (1 : ℝ) ≤ B ^ (2 * n * (c + 5)) := one_le_pow₀ hB1
    rcases le_total b₁' (2 * b * n) with h | h
    · rw [toSynInProof, max_eq_right h]
      have h1 : q ^ (2 * b * n) = (q ^ b) ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have h2 : (q ^ b) ^ (2 * n) ≤ (B ^ (c + 5)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hPowEqBy_18 _
      have h3 : (B ^ (c + 5)) ^ (2 * n) = B ^ (2 * n * (c + 5)) := by rw [← pow_mul]; ring_nf
      have h4 : (1 : ℝ) ≤ B * (Y ^ n₁ * B ^ (c + 6)) := one_le_mul_of_one_le_of_one_le hB1 hX₁
      rw [h1]
      calc (q ^ b) ^ (2 * n) ≤ B ^ (2 * n * (c + 5)) := h3 ▸ h2
        _ = 1 * B ^ (2 * n * (c + 5)) := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    · rw [toSynInProof, max_eq_left h]
      calc q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := hPowEqBy_576
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) := mul_le_mul_of_nonneg_right coeffInProof_55 (by positivity)
        _ = B * (Y ^ n₁ * B ^ (c + 6)) * 1 := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_left hpowImpl (by positivity)
  have hk1Impl : 4 * b * n + b₁ + b ≤ k := by
    have hexpImpl : (c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5)) ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + b₁ + b) ≤ q ^ k := by
      calc q ^ (4 * b * n + b₁ + b) = (q ^ b) ^ (4 * n + 1) * q ^ b₁ := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * n + 1) * (B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hPowEqBy_18 _) hPowEqBy_400 (by positivity) (by positivity)
        _ = Y ^ n₁ * B ^ ((c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5))) := by
            rw [← pow_mul]; ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hexpImpl) (by positivity)
        _ ≤ q ^ k := hlowImpl
    exact (pow_le_pow_iff_right₀ hq1Impl).1 hle
  have hk2Impl : 4 * b * n + 4 * b + n ≤ k := by
    have hexpImpl : (c + 5) * (4 * (n + 1)) + n ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + 4 * b + n) ≤ q ^ k := by
      calc q ^ (4 * b * n + 4 * b + n) = (q ^ b) ^ (4 * (n + 1)) * q ^ n := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * (n + 1)) * B ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hPowEqBy_18 _) (pow_le_pow_left₀ hq0Impl.le coeffInProof_55 _)
              (by positivity) (by positivity)
        _ = B ^ ((c + 5) * (4 * (n + 1)) + n) := by rw [← pow_mul, ← pow_add]
        _ ≤ B ^ (10 * (c + 5) * (n + 1)) := pow_le_pow_right₀ hB1 hexpImpl
        _ = 1 * B ^ (10 * (c + 5) * (n + 1)) := by ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) := mul_le_mul_of_nonneg_right hHahnSeriesIdentity (by positivity)
        _ ≤ q ^ k := hlowImpl
    exact (pow_le_pow_iff_right₀ hq1Impl).1 hle
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, 2 * b * n + b₀ = k := ⟨k - 2 * b * n, by omega⟩
  have coefficientNormMvPolynomial : (8 : ℝ) ≤ T ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2Impl 3
    norm_num at h
    linarith
  have coefficientNormInProof_3 : (32 : ℝ) ≤ T ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2Impl 5
    norm_num at h
    linarith
  have hn1 : (n : ℝ) + 1 ≤ T := by linarith
  have hcoordEach_2 : 8 * ((n : ℝ) + 1) ≤ T ^ 4 := by
    have h : T ^ 4 = T ^ 3 * T := by ring
    rw [h]
    nlinarith
  have subgroupInProof_18 : 32 * ((n : ℝ) + 1) ≤ T ^ 6 := by
    have h : T ^ 6 = T ^ 5 * T := by ring
    rw [h]
    nlinarith
  have hLe_105 : β ≤ β ^ 4 := le_self_pow₀ hβ (by norm_num)
  have hPowEqLeSelfPow_8 : β ≤ β ^ 6 := le_self_pow₀ hβ (by norm_num)
  have frameInProof_8 : β * T ^ 4 ≤ q ^ b := by
    calc β * T ^ 4 ≤ β ^ 4 * T ^ 4 := mul_le_mul_of_nonneg_right hLe_105 (by positivity)
      _ = B ^ 4 := by rw [hBdefImpl]; ring
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  have hPowIdentity_814 : Y ^ n₁ * B ^ (c + 6) ≤ q ^ b₁ :=
    le_trans hAddEqLeMaxRight (pow_le_pow_right₀ hq1Impl.le (le_max_left _ _))
  have h42 : 4 * b * n = 2 * (2 * b * n) := by ring
  refine ⟨b, b₀, b₁, hb1, le_max_right _ _, by omega, by omega, hb₀, ?_, ?_, ?_, ?_, ?_⟩
  · calc T ^ c ≤ B ^ c := pow_le_pow_left₀ hT0Impl.le hTB c
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  · rw [div_le_iff₀ (by positivity)]
    calc 8 * ((n : ℝ) + 1) ≤ T ^ 4 := hcoordEach_2
      _ = 1 * T ^ 4 := by ring
      _ ≤ (τ * β) * T ^ 4 := mul_le_mul_of_nonneg_right hAlgebraMapIdentity_9 (by positivity)
      _ = τ * (β * T ^ 4) := by ring
      _ ≤ τ * q ^ b := mul_le_mul_of_nonneg_left frameInProof_8 hτ.le
  · have hPowEqBy_342 : Y ^ n₁ * (β * T ^ 6) ≤ q ^ b₁ := by
      calc Y ^ n₁ * (β * T ^ 6) ≤ Y ^ n₁ * (β ^ 6 * T ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPowEqLeSelfPow_8 (by positivity)) (by positivity)
        _ = Y ^ n₁ * B ^ 6 := by rw [hBdefImpl]; ring
        _ ≤ Y ^ n₁ * B ^ (c + 6) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
        _ ≤ q ^ b₁ := hPowIdentity_814
    calc 32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ T ^ 6 * Y ^ n₁ := mul_le_mul_of_nonneg_right subgroupInProof_18 (by positivity)
      _ = 1 * (T ^ 6 * Y ^ n₁) := by ring
      _ ≤ (τ * β) * (T ^ 6 * Y ^ n₁) := mul_le_mul_of_nonneg_right hAlgebraMapIdentity_9 (by positivity)
      _ = τ * (Y ^ n₁ * (β * T ^ 6)) := by ring
      _ ≤ τ * q ^ b₁ := mul_le_mul_of_nonneg_left hPowEqBy_342 hτ.le
  · calc Y ^ n₁ * B ^ c ≤ Y ^ n₁ * B ^ (c + 6) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
      _ ≤ q ^ b₁ := hPowIdentity_814
  · have hN : (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ 2 * k * (n₁ + 2) := by
      have e : 2 * b * n + b + b₀ + b₁ ≤ 2 * k := by omega
      calc (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ (n + 2) * (2 * k) := Nat.mul_le_mul_left _ e
        _ ≤ (n₁ + 2) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * k * (n₁ + 2) := by ring
    have realInProof_33 : ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) := by
      exact_mod_cast hN
    have differentiableOnEqExp : 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q ≤ T := by
      have h := Real.log_le_log (pow_pos hq0Impl _) hupImpl
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h
      exact h
    calc ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) * Real.log q
        ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q :=
          mul_le_mul_of_nonneg_right realInProof_33 (Real.log_nonneg hq1Impl.le)
      _ ≤ T := differentiableOnEqExp

end ZeroFreeHalfPlane
