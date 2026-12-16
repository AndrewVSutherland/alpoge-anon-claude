import Mathlib

noncomputable section
namespace Arithmetic.IntegralPoints
open MvPolynomial

def indicatorIdentity_2 (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def SizedImpl (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def MvPolynomialSizedCondition_2 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), SizedImpl f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ indicatorIdentity_2 δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ indicatorIdentity_2 δ H)

def MvPolynomialSizedCondition_3 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), SizedImpl f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ indicatorIdentity_2 δ H

def topInProof_32 (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def ComputablePredTopCondition : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, topInProof_32 L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, topInProof_32 L x y = 0)

end Arithmetic.IntegralPoints
