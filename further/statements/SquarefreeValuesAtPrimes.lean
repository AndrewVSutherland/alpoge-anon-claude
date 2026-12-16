import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Squarefree values at primes. If `f ∈ ℤ[X]` is separable over `ℚ`, has degree at least `1`, and for every
prime `ℓ` some integer `a` with `ℓ ∤ a` has `ℓ ^ 2 ∤ f(a)`, then `f(p)` is squarefree for infinitely many
primes `p`. The three hypotheses are explicit hypotheses of the internal theorem; there is no asymptotic count.
Proved in the source as `Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.infinite_prime_squarefree_eval`
(project 05). -/

noncomputable section

namespace SquarefreeValuesAtPrimes

open Polynomial

def LocallySquarefreeOnUnits (f : ℤ[X]) : Prop := ∀ l : ℕ, l.Prime → ∃ a : ℤ, ¬ (l : ℤ) ∣ a ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval a

def Statement : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → LocallySquarefreeOnUnits f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

end SquarefreeValuesAtPrimes
