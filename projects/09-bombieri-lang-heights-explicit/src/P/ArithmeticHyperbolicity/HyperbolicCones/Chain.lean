import P.ArithmeticHyperbolicity.HyperbolicCones.Brody

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

variable {N : ℕ}

inductive Chain (S : Set (Space N)) : ℝ → Space N → Space N → Prop
  | refl (p : Space N) (c : ℂ) : c ≠ 0 → Chain S 0 p (c • p)
  | step (L : ℝ) (p : Space N) (X : ℂ → Space N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → Chain S L p (X 0) →
        Chain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def HyperbolicModulo (S Δ : Set (Space N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, Chain S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def ConeSpaceCondition_4 : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (Space M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  IsClosedInsertCondition S → HyperbolicModulo S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.pts, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.pts, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.DerivCondition x D

def ArithmeticHyperbolicCondition_36 : Prop := DepLamAllDepData → ConeIsCompactCondition → ConeSpaceCondition_4

end Arithmetic.Hyperbolic
