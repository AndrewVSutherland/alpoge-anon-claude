import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition

namespace Arithmetic.D

theorem addBound_208 (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    Q ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    (c3Impl a N d + ofNatCond_2 a N d) * (c1 a N d + 1) ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    2 * (2 * algebraMapNeZero a N + 1) * c1 a N d ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) := by
  unfold arithmeticInProof_8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (c3Impl a N d + ofNatCond_2 a N d) * (c1 a N d + 1) ≤ (c3Impl a N d + ofNatCond_2 a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (c3Impl a N d + ofNatCond_2 a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * algebraMapNeZero a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * algebraMapNeZero a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * algebraMapNeZero a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem maxBound_133 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * primeWittVector a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * primeWittVector a N d := by
  unfold primeWittVector primeWittVector_2
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hMaxEqLeTrans_2 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem addBoundMaxBound (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) : ArithmeticCondition_308 c1 c3Impl ofNatCond_2 := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hbig hlo hupImpl hLENeZero
  obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6⟩ := addBound_208 c1 c3Impl ofNatCond_2 a N d J₀ Q
  obtain ⟨s1, s2⟩ := maxBound_133 ha hN hd
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hClosedBallMembership) hbig
  have e1 := below _ k1Impl
  have e2 := below _ k2Impl
  have e3Impl := below _ k3
  have e4 := below _ k4
  have e5 := below _ k5
  have e6 := below _ k6
  push_cast at e1 e2 e3Impl e4 e5 e6
  have charZeroSubEqZero : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have hmdImpl : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have hkInProof : 0 < primeWittVector a N d := by unfold primeWittVector primeWittVector_2; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (primeWittVector a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (primeWittVector a N d : ℝ) := by
    exact_mod_cast s2
  have hMaxIdentity_34 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast charZeroSubEqZero
  have hMaxIdentity_27 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast hmdImpl
  have aevalMemSubmodule : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have fractionRingAlgebraMap : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0Impl : (0 : ℝ) < (primeWittVector a N d : ℝ) := by exact_mod_cast hkInProof
  have hn1 : ((algebraMapNeZero a N + 1 : ℕ) : ℝ) = (algebraMapNeZero a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (primeWittVector a N d : ℝ)
  set n : ℝ := (algebraMapNeZero a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
  have hMulEqMulNonneg_32 : 0 ≤ c * X := mul_nonneg hc0 hClosedBallMembership
  have hcXImpl : c * X + X < h := by linarith
  have listHeightLog : 0 < h := by linarith
  have hAddEqAddComm_5 : 10 ≤ m := by linarith
  have hJImpl : 0 < m * h := mul_pos (by linarith) listHeightLog
  have houseInProof_8 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right hAddEqAddComm_5 listHeightLog.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hJImpl, ?_, ?_, ?_, div_nonneg (by linarith) hJImpl.le, div_mul_cancel₀ _ hJImpl.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ hJImpl]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hJImpl]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right hMaxIdentity_34 listHeightLog.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right hMaxIdentity_27 listHeightLog.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left e6.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have key2Impl : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hk0Impl hJImpl]
      have := mul_le_mul_of_nonneg_right key hk0Impl.le
      have := mul_le_mul_of_nonneg_right r1 listHeightLog.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((c3Impl a N d : ℝ) + ofNatCond_2 a N d) * (1 + c * X) ≤ ((c3Impl a N d : ℝ) + ofNatCond_2 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have f3Impl := mul_le_mul_of_nonneg_right r2 listHeightLog.le
    linarith

end Arithmetic.D
