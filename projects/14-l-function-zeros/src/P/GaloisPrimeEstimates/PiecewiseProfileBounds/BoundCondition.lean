module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.PairIdentityMax
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory.BoundCondition

theorem aevalIdentityEqPrev {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    aevalIdentity_4 1 0 om i = (prevImpl_2 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ prevImpl_2 1 om i := by
    cases i with
    | zero => rw [prevEqMax]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [prevIdentity]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def pairIdentity_12 (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => pairIdentity_3 1 0 N k - pairIdentity_3 1 0 N (k + 1)

theorem pairIdentityNonneg_4 (N k : ℕ) : 0 ≤ pairIdentity_12 N k := by
  cases k with
  | zero => simp [pairIdentity_12]
  | succ k => exact sub_nonneg.2 (antitonePairIdentity le_rfl N (Nat.le_succ k))

theorem pairIdentityIdentity_11 (N k : ℕ) :
    pairIdentity_12 (N + 1) (k + 1) = (pairIdentity_12 N k + 2 * pairIdentity_12 N (k + 1) + pairIdentity_12 N (k + 1 + 1)) / 4 := by
  have hn := pairIdentityNonneg 1 0 N
  simp only [pairIdentity_12, pairIdentityEqAevalIdentity]
  rw [aevalIdentityEqPrev hn, aevalIdentityEqPrev hn, prevIdentity]
  cases k with
  | zero => simp only [pairIdentity_12, prevEqMax]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [pairIdentity_12, prevIdentity]; ring

def boundCondition_9 (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def boundCondition_8 (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def boundCondition_10 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - boundCondition_9 L ^ N * boundCondition_8 L k / ((L : ℝ) + 1)

theorem valueNonneg_399 (L : ℕ) : 0 ≤ boundCondition_9 L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [boundCondition_9, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem valueNonneg_352 {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ boundCondition_8 L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem mulLePow_130 (L k : ℕ) : 4 * boundCondition_8 L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [boundCondition_8]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem boundConditionIdentity (L k : ℕ) : boundCondition_8 L k + 2 * boundCondition_8 L (k + 1) + boundCondition_8 L (k + 1 + 1) = 4 * boundCondition_8 L (k + 1) - 2 := by
  simp only [boundCondition_8]; push_cast; ring

theorem powBoundInProof_1418 (L N k : ℕ) : boundCondition_9 L ^ N * (boundCondition_8 L (k + 1) - 1 / 2) ≤ boundCondition_9 L ^ (N + 1) * boundCondition_8 L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * boundCondition_8 L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mulLePow_130 L (k + 1)]
  have hr : boundCondition_9 L * boundCondition_8 L (k + 1) = boundCondition_8 L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * boundCondition_8 L (k + 1) := by
    unfold boundCondition_9; ring
  have hp := pow_nonneg (valueNonneg_399 L) N
  calc boundCondition_9 L ^ N * (boundCondition_8 L (k + 1) - 1 / 2) ≤ boundCondition_9 L ^ N * (boundCondition_9 L * boundCondition_8 L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = boundCondition_9 L ^ (N + 1) * boundCondition_8 L (k + 1) := by rw [pow_succ]; ring

theorem pairIdentityBound_12 (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : boundCondition_10 L N k ≤ pairIdentity_12 N k := by
  have hL0Impl : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1Impl : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (valueNonneg_352 hk) hL1Impl.le
      simp only [boundCondition_10, pairIdentity_12, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ boundCondition_8 L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ hL1Impl, one_sub_div hL0Impl.ne', div_mul_eq_mul_div, div_le_iff₀ hL0Impl]
        simp only [boundCondition_8]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) hL0Impl.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : pairIdentity_12 0 (k + 1) = 0 := by simp [pairIdentity_12, pairIdentityEqZero_2]
      rw [hg]
      simp only [boundCondition_10, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (valueNonneg_399 L) (N + 1)) (valueNonneg_352 (Nat.zero_le (L + 1))))
        hL1Impl.le
      simp only [boundCondition_10, pairIdentity_12, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with hKStrictBound | hKStrictBound
      · have i0 := ih k (by omega)
        have i1Impl := ih (k + 1) (by omega)
        have i2Impl := ih (k + 1 + 1) (by omega)
        have avg : (boundCondition_10 L N k + 2 * boundCondition_10 L N (k + 1) + boundCondition_10 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - boundCondition_9 L ^ N * (boundCondition_8 L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := boundConditionIdentity L k
          simp only [boundCondition_10]
          push_cast
          linear_combination (-(boundCondition_9 L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (powBoundInProof_1418 L N k) hL1Impl.le
        rw [pairIdentityIdentity_11]
        simp only [boundCondition_10]
        linarith
      · have hLeAntisymmIdentity_3 : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) hKStrictBound
        have hw : boundCondition_8 L (k + 1) = 0 := by simp only [boundCondition_8]; push_cast; rw [hLeAntisymmIdentity_3]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ hL0Impl]; push_cast; linarith
        have := pairIdentityNonneg_4 (N + 1) (k        + 1)
        simp only [boundCondition_10, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem powLeOne_25 (L : ℕ) : boundCondition_9 L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : boundCondition_9 L = 1 - x := rfl
  have isIntegralInProof_183 : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have hM0Impl : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have hLamEqBy_7 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have hprodImpl : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [isIntegralInProof_183]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hLamEqBy_7 (pow_nonneg (by linarith) _)
    _ ≤ 1 := hprodImpl

theorem pairIdentityBound_6 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i - pairIdentity_3 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := pairIdentityBound_12 (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : pairIdentity_12 ((4 * j + 2) ^ 3) (i + 1) = pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i - pairIdentity_3 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [boundCondition_10]
  have hb := powLeOne_25 (4 * j)
  have hp := pow_nonneg (valueNonneg_399 (4 * j)) ((4 * j + 2) ^ 3)
  have hw := mulLePow_130 (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := boundCondition_9 (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := boundCondition_8 (4 * j) (i + 1) with starInProof_8
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory.BoundCondition
