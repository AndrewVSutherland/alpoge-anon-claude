import P.ArithmeticHyperbolicity.HyperbolicCones.Chain
import P.BombieriLangHeights.SearchProcedures.SearchProcedure

namespace Arithmetic.SearchHeights

open NumberField Module Height V.SchemeSetting

def zerosOf {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List SearchProcedure) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def HyperbolicAlgorithm : Prop := ∃ f : (ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : SearchProcedure) (G H : List SearchProcedure) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G) →
    (∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H) →
    Hyperbolic.HyperbolicModulo (zerosOf θ N G \ {0}) (zerosOf θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ zerosOf t N G \ zerosOf t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SearchHeights
