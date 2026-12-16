module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.AddCommMonoidEquivFinOfCardEq
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def mvPolynomialPolynomial_3 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma matrixIdentity_633 (x x' y : zMod n) : matrixInProof_191 K n (x + x') y = matrixInProof_191 K n x y * matrixInProof_191 K n x' y := by
  simp only [matrixInProof_191, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma matrixIdentity_158 (x y : zMod n) : matrixInProof_191 K n x y = matrixInProof_191 K n y x := by
  simp only [matrixInProof_191, mul_comm]
lemma matrixIdentity_206 (x y y' : zMod n) : matrixInProof_191 K n x (y + y') = matrixInProof_191 K n x y * matrixInProof_191 K n x y' := by
  rw [matrixIdentity_158, matrixIdentity_633, matrixIdentity_158 y, matrixIdentity_158 y']
lemma matrixIdentity_678 (x y : zMod n) : ∃ b, matrixInProof_191 K n x y = mvPolynomialPolynomial_3 K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma matrixEqOne_40 (x y : zMod n) : matrixInProof_191 K n x y * matrixInProof_191 K n x y = 1 := by
  simp only [matrixInProof_191, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma matrixIdentity_383 (h2 : (2:K) ≠ 0) (x y : zMod n) :
    ∑ t, (2 ^ n)⁻¹ * matrixInProof_191 K n x t * matrixInProof_191 K n t y = adjoinEqTop (x = y) := by
  simp only [mul_assoc, matrixIdentity_158 _ y, ← matrixIdentity_633, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [matrixIdentity_633, matrixEqOne_40, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : matrixInProof_191 K n (x + y) (Pi.single i 1) = -1 := by
    simp [matrixInProof_191, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : zMod n)) (matrixInProof_191 K n (x + y))
  simp only [Equiv.coe_addRight, matrixIdentity_206, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, matrixInProof_191 K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, adjoinEqTop, hxy]

end MulUnusedSectionVarsTheory
