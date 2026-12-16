module

public import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrix

@[expose] public section

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition

private theorem powBoundInProof_357 (N c n : ℕ) : natDegreeMvPolynomial N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [natDegreeMvPolynomial, pow_zero]; omega
  | succ n ih =>
    rw [natDegreeMvPolynomial, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem powBoundInProof_234 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ arithmeticInProof a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = arithmeticInProof a (N + c) := rfl

private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) :
    arithmeticInProof a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := h
  have hidImpl : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastInProof x)
  have h8Impl : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hidImpl 8 b
  calc arithmeticInProof a b ≤ G b := hcastInProof b
    _ ≤ G (G^[8] b) := hmono h8Impl
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hitImpl b

theorem powBoundArithmetic : ArithmeticCondition_26 := by
  intro a G G' h N c n hn
  exact ⟨natDegreeMvPolynomial N c n, (powBoundInProof_357 N c n).trans ((powBoundInProof_234 hn).trans
    (hmonoLeSelfPowLe h _)), Arithmetic.WittVectorMethod.Loc.SizedImpl.huSubsingletonOrNontrivial monotoneWittVector N c n⟩

end Arithmetic.V.GrowthSteps

end
