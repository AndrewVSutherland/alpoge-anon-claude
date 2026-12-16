import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Arithmetic.FixedDegree

def arithmeticFixedDegree_7 (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def arithmeticFixedDegree_6 (T g n : ℕ) : ℕ := g * (g + arithmeticFixedDegree_7 T g * (n * g + g + 1) + 1)

def lenInProof_4 (T g n len : ℕ) : ℕ :=
  ((g + n + g + arithmeticFixedDegree_7 T g + 2) * (arithmeticFixedDegree_6 T g n + 2) ^ len) ^ 10

def lenInProof_3 (T g n len : ℕ) : ℕ := lenInProof_4 T g n len ^ 3 + arithmeticFixedDegree_7 T g + 2 * g + 4

theorem powLeLen (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    arithmeticFixedDegree_6 T g n * (arithmeticFixedDegree_6 T g n + 2) ^ a ≤ lenInProof_3 T g n len := by
  unfold lenInProof_3 lenInProof_4
  set H := arithmeticFixedDegree_6 T g n
  set K := g + n + g + arithmeticFixedDegree_7 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem lenBound_2 (T g n len : ℕ) :
    lenInProof_4 T g n len + 1 ≤ lenInProof_3 T g n len := by
  unfold lenInProof_3
  have h : lenInProof_4 T g n len ≤ lenInProof_4 T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end Arithmetic.FixedDegree
