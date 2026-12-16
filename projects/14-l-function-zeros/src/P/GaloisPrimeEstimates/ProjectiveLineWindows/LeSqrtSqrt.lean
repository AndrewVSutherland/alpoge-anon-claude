module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases

theorem addBound_110 {B d d' logSqrt_2 hFinrankEqBBound logSqrt_3 ex : ℝ} (hB : B ≤ d * (logSqrt_2 + hFinrankEqBBound) + ex) (hQ : 2 * logSqrt_2 ≤ logSqrt_3)
    (hd' : 0 ≤ d') : B + logSqrt_2 * (2 * d' - d) ≤ d' * logSqrt_3 + d * hFinrankEqBBound + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def sqrtInProof_9 (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem sqrtEqQ (b q : ℕ) : sqrtInProof_9 b q 0 = q := rfl

theorem sqrtIdentity_4 (b q j : ℕ) : sqrtInProof_9 b q (j + 1) = Nat.sqrt (sqrtInProof_9 b q j) * b := by
  unfold sqrtInProof_9
  rw [Function.iterate_succ_apply']

theorem oneLeSqrt {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ sqrtInProof_9 b q j := by
  induction j with
  | zero => simpa [sqrtEqQ] using hq
  | succ j ih =>
    rw [sqrtIdentity_4]
    have : 1 ≤ Nat.sqrt (sqrtInProof_9 b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem logBound_113 (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem logBound_469 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtInProof_9 b q (j + 1)) - 2 * Real.log b ≤ (Real.log (sqrtInProof_9 b q j) - 2 * Real.log b) / 2 := by
  rw [sqrtIdentity_4]
  have hx1 : 1 ≤ sqrtInProof_9 b q j := oneLeSqrt hb hq j
  have hs1 : 1 ≤ Nat.sqrt (sqrtInProof_9 b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (sqrtInProof_9 b q j) := by exact_mod_cast hs1
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := logBound_113 (sqrtInProof_9 b q j)
  push_cast
  rw [Real.log_mul hs0.ne' hb0Impl.ne']
  linarith

theorem logBound_474 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtInProof_9 b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [sqrtEqQ]
  | succ j ih =>
    calc Real.log (sqrtInProof_9 b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (sqrtInProof_9 b q j) - 2 * Real.log b) / 2 := logBound_469 hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem sqrtLtPow_2 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : sqrtInProof_9 b q N < b ^ 4 := by
  have hle := logBound_474 hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (sqrtInProof_9 b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have realInProof_35 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (sqrtInProof_9 b q N) :=
    Real.log_le_log realInProof_35 (by exact_mod_cast hc)
  linarith

theorem sqrtStrictBound {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, sqrtInProof_9 b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ sqrtInProof_9 b q j := by
  classical
  have hex : ∃ i, sqrtInProof_9 b q i < b ^ 4 := ⟨N, sqrtLtPow_2 hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (sqrtLtPow_2 hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem powLeSqrt {b q j : ℕ} (h : b ^ 4 ≤ sqrtInProof_9 b q j) : b ^ 3 ≤ sqrtInProof_9 b q (j + 1) := by
  rw [sqrtIdentity_4]
  have : b ^ 2 ≤ Nat.sqrt (sqrtInProof_9 b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (sqrtInProof_9 b q   j) * b := Nat.mul_le_mul_right b this

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
