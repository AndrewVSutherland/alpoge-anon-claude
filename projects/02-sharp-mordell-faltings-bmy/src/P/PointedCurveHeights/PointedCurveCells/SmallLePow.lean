import P.PointedCurveHeights.CurvesDiscsAndForms.RingSeminormSmall

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.SmallIsDomainCondition.ZifyFactorialLeTheory
open Arithmetic.MilnorWood.GenusImpl

theorem powBoundInProof_1408 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem mulBoundInProof_118 (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (powBoundInProof_1408 s)

theorem addBound_78 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := powBoundInProof_1408 s
  nlinarith

theorem sStrictBound (s : ℕ) : s < ex s := by
  have := addBound_78 s
  omega

theorem powBoundInProof_121 (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (powBoundInProof_1408 s)

theorem powBoundInProof_1627 (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem factorialBound_30 (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem monotoneInProof_37 : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem monotoneInProof_72 (n : ℕ) : Monotone ex^[n] := monotoneInProof_37.iterate n

theorem addLePow_66 (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := sStrictBound s
    omega

theorem powBoundInProof_944 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact monotoneInProof_72 m (le_trans (Nat.le_add_left s k) (addLePow_66 k s))

theorem powBoundInProof_891 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := powBoundInProof_1408 g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := powBoundInProof_121 _
    _ = ex^[2] g := rfl

theorem smallLePow_4 (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := powBoundInProof_891 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := powBoundInProof_121 _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := factorialBound_30 _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.SmallIsDomainCondition.ZifyFactorialLeTheory
