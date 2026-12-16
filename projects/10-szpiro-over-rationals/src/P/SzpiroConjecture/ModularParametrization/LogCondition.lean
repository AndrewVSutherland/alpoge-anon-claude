module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Real

private lemma powBoundInProof_846 {M Y : ℝ} (hM : 1 ≤ M) (hY0Impl : 0 ≤ Y) (hY : Y ≤ 1 / (4 * M ^ 2)) :
    3 / (8 * M ^ 2) ≤ 1 / M ^ 2 - 2 * Y ^ 2 - 2 * Y := by
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have ht0Impl : 0 < 1 / M ^ 2 := by positivity
  have ht1Impl : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2
  have hTendstoIdentity_2 : Y ≤ 1 / M ^ 2 / 4 := by
    calc Y ≤ 1 / (4 * M ^ 2) := hY
      _ = 1 / M ^ 2 / 4 := by rw [div_div, mul_comm]
  have coreCondition_54 : 3 / (8 * M ^ 2) = 3 * (1 / M ^ 2) / 8 := by field_simp
  rw [coreCondition_54]
  nlinarith [mul_le_mul hTendstoIdentity_2 hTendstoIdentity_2 hY0Impl (by positivity)]

private lemma addBound_424 (n : ℕ) :
    (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
  have h : n ≤ 2 * (n / 2) + 1 := by omega
  exact_mod_cast h

private lemma mulLeLog_13 {ε c a : ℝ} (hε : 0 < ε) :
    ¬ ∀ D : ℕ, 1 ≤ D → ε * D ≤ c + a * log (D + 1) := by
  intro h
  set K : ℝ := 2 * |a| / ε + 1 with hK
  have hK0 : 0 < K := by positivity
  have haK : |a| ≤ ε * K / 2 := by
    have : ε * K / 2 = |a| + ε / 2 := by rw [hK]; field_simp
    rw [this]; linarith
  have differentiableOnEqExp : ∀ x : ℝ, 0 < x → log x ≤ log K + x / K := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hK0)
    rw [Real.log_div hx.ne' hK0.ne'] at h1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (c + |a| * log K + ε / 2) / ε)
  have hD1 : 1 ≤ max N 1 := le_max_right _ _
  have hDN : (N : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast le_max_left _ _
  have hD := h (max N 1) hD1
  set D : ℕ := max N 1
  have hx : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hAlgebraMapNeZero : 0 ≤ log ((D : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  have h2 : a * log ((D : ℝ) + 1) ≤ |a| * log ((D : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self a) hAlgebraMapNeZero
  have h3 : |a| * log ((D : ℝ) + 1) ≤ |a| * (log K + ((D : ℝ) + 1) / K) :=
    mul_le_mul_of_nonneg_left (differentiableOnEqExp _ hx) (abs_nonneg a)
  have h4 : |a| * (((D : ℝ) + 1) / K) ≤ ε / 2 * ((D : ℝ) + 1) := by
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_right haK hx.le]
  have h5 : 2 * (c + |a| * log K + ε / 2) / ε < D := lt_of_lt_of_le hN hDN
  rw [div_lt_iff₀ hε] at h5
  rw [mul_add] at h3
  linarith

private lemma aevalIdentityLeMax (C₁ : ℝ) {M Y : ℝ} (hM : 1 ≤ M) (logInProof_161 : 1 / (8 * M ^ 2) ≤ Y)
    (hYLePow : Y ≤ 1 / (4 * M ^ 2)) :
    2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y)) ≤ 2 * |log C₁| + 90 * log (2 * M) := by
  have hM0Impl : 0 < M := by linarith
  have hY0Impl : 0 < Y := lt_of_lt_of_le (by positivity) logInProof_161
  have hMulEqMulPos_7 : 0 < M * Y := mul_pos hM0Impl hY0Impl
  rw [div_le_iff₀ (by positivity)] at logInProof_161
  rw [le_div_iff₀ (by positivity)] at hYLePow
  have hMulEqOne_2 : M * Y ≤ M * (M * Y) := by nlinarith
  have hPowStrictBound_3 : Y ≤ 1 / 4 := by nlinarith
  have hPowEqPowLePowLeft_6 : 8 * M ^ 2 ≤ (2 * M) ^ 3 := by nlinarith
  have hPowEqPowLePowLeft_8 : 8 * M ≤ (2 * M) ^ 3 := by nlinarith
  have hPowEqDivLeIff : 1 / Y ≤ 8 * M ^ 2 := by rw [div_le_iff₀ hY0Impl]; linarith
  have hLeDivIffIdentity_5 : 1 ≤ 1 / Y := by rw [le_div_iff₀ hY0Impl]; linarith
  have hMulEqDivLeIff_2 : 1 / (M * Y) ≤ 8 * M := by rw [div_le_iff₀ hMulEqMulPos_7]; nlinarith
  have hMulEqLeDivIff : 1 ≤ 1 / (M * Y) := by rw [le_div_iff₀ hMulEqMulPos_7]; nlinarith
  have toIntegerInProof : log ((2 * M) ^ 3) = 3 * log (2 * M) := by rw [Real.log_pow]; norm_num
  have hLLeY : log (1 / Y) ≤ 3 * log (2 * M) := by
    rw [← toIntegerInProof]; exact Real.log_le_log (by positivity) (hPowEqDivLeIff.trans hPowEqPowLePowLeft_6)
  have hLogEqBy_163 : log (1 / (M * Y)) ≤ 3 * log (2 * M) := by
    rw [← toIntegerInProof]; exact Real.log_le_log (by positivity) (hMulEqDivLeIff_2.trans hPowEqPowLePowLeft_8)
  have hLogEqLogNonneg_96 : 0 ≤ log (1 / (M * Y)) := Real.log_nonneg hMulEqLeDivIff
  have hOneBound_24 : log (C₁ / Y ^ 12) ≤ |log C₁| + 12 * log (1 / Y) := by
    have hLogEqLogNonneg_33 : 0 ≤ log (1 / Y) := Real.log_nonneg hLeDivIffIdentity_5
    rcases eq_or_ne C₁ 0 with h | h
    · rw [h, zero_div, Real.log_zero, abs_zero]; linarith
    · rw [Real.log_div h (by positivity), Real.log_pow, one_div, Real.log_inv]
      push_cast
      linarith [le_abs_self (log C₁)]
  nlinarith [mul_le_mul_of_nonneg_right hPowStrictBound_3 hLogEqLogNonneg_96]

private lemma logBound_619 (C₁ : ℝ) (M m : ℕ) (Y A₀ A₁ : ℝ) (hM : 1 ≤ M)
    (logInProof_161 : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (hYLePow : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (hD : ∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) *
      (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) :
    (m : ℝ) ≤ (2 * |log C₁| / log 2 + 90) * (M : ℝ) ^ 2 * log (2 * M) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hY0Impl : 0 < Y := lt_of_lt_of_le (by positivity) logInProof_161
  have frameInProof_3 : 3 / (8 * (M : ℝ) ^ 2) ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y :=
    powBoundInProof_846 hMr hY0Impl.le hYLePow
  have hL := aevalIdentityLeMax C₁ hMr logInProof_161 hYLePow
  set B := 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y with hB
  set L := 2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y)) with hLdef
  have hToRealEqENNReal_2 : 0 < B := lt_of_lt_of_le (by positivity) frameInProof_3
  have matrixInProof_956 : 0 ≤ π * B := by positivity
  have hstepImpl : π * B * m ≤ L := by
    by_contra hlt
    push Not at hlt
    apply mulLeLog_13 (c := A₀ - π * B * ((m : ℝ) - 1)) (a := A₁)
      (sub_pos.mpr hlt)
    intro D hD1
    have h := hD D hD1
    have hfl := addBound_424 (m * (D + 1))
    push_cast at hfl
    have h' := mul_le_mul_of_nonneg_left hfl matrixInProof_956
    linarith
  have hinv : 1 / (M : ℝ) ^ 2 ≤ π * B := by
    have coreCondition_54 : 3 / (8 * (M : ℝ) ^ 2) = 3 * (1 / (M : ℝ) ^ 2) / 8 := by field_simp
    have ht0Impl : 0 < 1 / (M : ℝ) ^ 2 := by positivity
    rw [coreCondition_54] at frameInProof_3
    nlinarith [Real.pi_gt_three]
  have hm : (m : ℝ) ≤ (M : ℝ) ^ 2 * L := by
    have h1 : 1 / (M : ℝ) ^ 2 * m ≤ L :=
      (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg m)).trans hstepImpl
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hM2.le
    rwa [← mul_assoc, mul_one_div_cancel hM2.ne', one_mul] at h2
  have hLogIdentity_3 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl2Impl : log 2 ≤ log (2 * (M : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hk0Impl : 0 ≤ 2 * |log C₁| / log 2 := by positivity
  have hk : 2 * |log C₁| = 2 * |log C₁| / log 2 * log 2 := by field_simp
  have hK : L ≤ (2 * |log C₁| / log 2 + 90) * log (2 * (M : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hl2Impl hk0Impl]
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hK hM2
  linarith

private lemma logBound_641 {C₁ : ℕ} (hC₁ : 1 ≤ C₁) :
    2 * |log (C₁ : ℝ)| / log 2 + 90 ≤ (logInProof_64 C₁ : ℝ) := by
  have hC : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  have hAlgebraMapNeZero : 0 ≤ log (C₁ : ℝ) := Real.log_nonneg hC
  have hLogIdentity_3 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlt : (C₁ : ℝ) < 2 ^ (Nat.log 2 C₁ + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) C₁
  have hle : log (C₁ : ℝ) ≤ (Nat.log 2 C₁ + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hlt.le)
  rw [abs_of_nonneg hAlgebraMapNeZero, logInProof_64]
  push_cast at hle ⊢
  have : 2 * log (C₁ : ℝ) / log 2 ≤ 2 * ((Nat.log 2 C₁ : ℝ) + 1) := by
    rw [div_le_iff₀ hLogIdentity_3]; linarith
  linarith

theorem logCondition_9 : LogCondition_21 := by
  intro C₁ hC₁ M m Y A₀ A₁ hM logInProof_161 hYLePow hD
  have h := logBound_619 (C₁ : ℝ) M m Y A₀ A₁ hM logInProof_161 hYLePow hD
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hML : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := by positivity
  have hk := logBound_641 hC₁
  calc (m : ℝ) ≤ (2 * |log (C₁ : ℝ)| / log 2 + 90) * (M : ℝ) ^ 2 * log (2 * M) := h
    _ = (2 * |log (C₁ : ℝ)| / log 2 + 90) * ((M : ℝ) ^ 2 * log (2 * M)) := by ring
    _ ≤ (logInProof_64 C₁ : ℝ) * ((M : ℝ) ^ 2 * log (2 * M)) :=
      mul_le_mul_of_nonneg_right hk hML
    _ = (logInProof_64 C₁ : ℝ) * (M : ℝ) ^ 2 * log (2 * M) := by ring

end Corollaries
