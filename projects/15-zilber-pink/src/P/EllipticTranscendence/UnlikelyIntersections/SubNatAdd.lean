import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IdealMvPolynomialCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SubmoduleDimCondition

noncomputable section

def mvPolynomialGt_4 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def submoduleZMod_12 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def submoduleZMod_122 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q ∧ ∀ j : Fin n, submoduleZMod_12 P j ≠ 0}

def polynomialMvPolynomial_2 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialGt_4 '' submoduleZMod_122 a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (DimFinrankCondition_2.finrankSubmodule_2 (submoduleZMod_12 '' submoduleZMod_122 a n q) : ℤ)) - (UnlikelyIntersections.trdegMvPolynomial q : ℤ)

def IdealMvPolynomialCondition_25 : Prop :=
  DimFinrankCondition_2.NumberFieldFinrankCondition_114 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ polynomialMvPolynomial_2 a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → polynomialMvPolynomial_2 a n q < e → ∃ q' ∈ Qs, q' ≤ q

def IdealMvPolynomialCondition_18 : Prop :=
  DimFinrankCondition_2.NumberFieldFinrankCondition_114 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → polynomialMvPolynomial_2 a n q < polynomialMvPolynomial_2 a n q'}.Finite

theorem subInProof_178 (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end SubmoduleDimCondition
