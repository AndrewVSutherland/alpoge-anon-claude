module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CastRingHomSeparableCondition_45

theorem evalEqCoeff_29 {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem squarefreeInProof_9 {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end CastRingHomSeparableCondition_45

open CastRingHomSeparableCondition_45 in
theorem squarefreeCoeff : CastRingHomSeparableCondition_45 := by
  intro f _ hdegImpl hloc
  have hc : Squarefree (f.coeff 0) := by
    refine squarefreeInProof_9 fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [evalEqCoeff_29 hdegImpl] at ha
  have hsetImpl : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, evalEqCoeff_29 hdegImpl, hc, and_true]
  rw [hsetImpl]
  exact Nat.infinite_setOfPred_prime

end Arithmetic.PolynomialAbcCorollaries
