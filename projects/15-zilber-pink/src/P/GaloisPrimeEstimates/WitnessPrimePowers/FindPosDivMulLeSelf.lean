module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open Classical in
def findInProof_5 (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def findInProof (P : ℕ) (x : ℝ) : ℕ := P ^ findInProof_5 P x

def findInProof_2 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := findInProof P x ^ (n + 3)

def findInProof_3 (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := findInProof_2 P x n * (q / (findInProof_2 P x n * findInProof P x ^ j))

def findInProof_4 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := findInProof_2 P x n * findInProof P x

theorem xLeFind {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ findInProof P x ∧ (findInProof P x : ℝ) < P * x ∧ P ∣ findInProof P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ findInProof_5 P x ∧ 0 < findInProof_5 P x ∧
      (P : ℝ) ^ (findInProof_5 P x - 1) < x := by
    unfold findInProof_5
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold findInProof
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ findInProof_5 P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem findPos (P : ℕ) (x : ℝ) : 0 < findInProof P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : findInProof_5 0 x = 0 := by
      unfold findInProof_5
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [findInProof, h0]
  · unfold findInProof
    exact pow_pos hP _

theorem findDivisibility (P : ℕ) (x : ℝ) (n q j : ℕ) :
    findInProof_2 P x n ∣ findInProof_3 P x n q j ∧ findInProof_2 P x n ∣ findInProof_4 P x n ∧ findInProof P x ∣ findInProof_2 P x n := by
  unfold findInProof_3 findInProof_4 findInProof_2
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem findBound (P : ℕ) (x : ℝ) (n q j : ℕ) :
    findInProof_3 P x n q j * findInProof P x ^ j ≤ q ∧
      (q : ℝ) - findInProof_2 P x n * findInProof P x ^ j ≤ findInProof_3 P x n q j * findInProof P x ^ j := by
  have hΓ := findPos P x
  have hs : 0 < findInProof_2 P x n := by unfold findInProof_2; exact pow_pos hΓ _
  have hsG : 0 < findInProof_2 P x n * findInProof P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : findInProof_3 P x n q j * findInProof P x ^ j
      = q / (findInProof_2 P x n * findInProof P x ^ j) * (findInProof_2 P x n * findInProof P x ^ j) := by
    unfold findInProof_3; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < findInProof_3 P x n q j * findInProof P x ^ j + findInProof_2 P x n * findInProof P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (findInProof_3 P x n q j : ℝ) * (findInProof P x : ℝ) ^ j
      + (findInProof_2 P x n : ℝ) * (findInProof P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem findBound_2 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    findInProof_3 P x n q (j + 1) * findInProof P x ≤ findInProof_3 P x n q j := by
  unfold findInProof_3
  rw [pow_succ, ← mul_assoc (findInProof_2 P x n),
    ← Nat.div_div_eq_div_mul q (findInProof_2 P x n * findInProof P x ^ j) (findInProof P x),
    mul_assoc (findInProof_2 P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem findBound_3 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : findInProof_2 P x n * findInProof P x ^ j ≤ q) : findInProof_2 P x n ≤ findInProof_3 P x n q j ∧ 0 < findInProof_3 P x n q j := by
  have hΓ := findPos P x
  have hs : 0 < findInProof_2 P x n := by unfold findInProof_2; exact pow_pos hΓ _
  have hsG : 0 < findInProof_2 P x n * findInProof P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (findInProof_2 P x n * findInProof P x ^ j) := Nat.div_pos hq hsG
  unfold findInProof_3
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
