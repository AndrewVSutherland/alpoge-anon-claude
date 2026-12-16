import P.ShafarevichVarieties.NonIsotrivialFamilies.Hyperbolic
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType

noncomputable section

open MvPolynomial Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace SmoothHypersurfaces.Quantitative

def MvPolynomialIdealCondition_3 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm F →
  (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → Log.OffBoundary g e x O →
    ∃ (F' : MvPolynomial (Fin n) K) (h : GL (Fin n) (AlgebraicClosure K)),
      (∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F' ∧ IsSmoothForm F₀) ∧
        map (algebraMap K (AlgebraicClosure K)) F' = subst h.val (map (algebraMap K (AlgebraicClosure K)) F)) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios k p m (fun i => BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Log.IsLogOn g e x O (BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i))

end SmoothHypersurfaces.Quantitative
