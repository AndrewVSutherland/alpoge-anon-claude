import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

namespace Arithmetic.FixedDegree
open Fintype (card)
open SumAssocPolyTheory (ArithmeticFixedDegreeCarrier)

namespace CardCondition_27

theorem cardIdentity_105 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (ArithmeticFixedDegreeCarrier s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [ArithmeticFixedDegreeCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem powBoundInProof_321 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem addLeMax_3 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end CardCondition_27

theorem cardIdentityLeAddRight : CardCondition_27 := by
  intro s r φ _
  rw [CardCondition_27.cardIdentity_105]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := CardCondition_27.powBoundInProof_321 (n := s + r) hs
  have h2 := CardCondition_27.addLeMax_3 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end Arithmetic.FixedDegree
