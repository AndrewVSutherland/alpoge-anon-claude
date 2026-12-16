import P.PointedCurveHeights.CurvesDiscsAndForms.IsDisc

noncomputable section

open NumberField Height Module MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

def IsSmoothFormImpl {R : Type} [CommRing R] (G : MvPolynomial (Fin 3) R) : Prop := ∀ (L : Type) [Field L] (ρ : R →+* L)
  (x : Fin 3 → L), G.eval₂ ρ x = 0 → (∀ i, (pderiv i G).eval₂ ρ x = 0) → x = 0

def NumberFieldFinrankCondition_68 (δ r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (G : MvPolynomial (Fin 3) F) (x : Fin 3 → F), G.IsHomogeneous δ → IsSmoothFormImpl G → eval x G = 0 →
    (δ - 3 : ℝ) * logHeight x ≤ (3 * (δ - 1) ^ 2 - 1 + ε) * logHeight (fun m : G.support => G.coeff m) +
      (1 + ε) * Real.log |(NumberField.discr F : ℝ)| + B

def ArithmeticCondition_103 : Prop := ∀ δ r : ℕ, 3 ≤ δ → ∀ ε > (0 : ℝ), ∃ B : ℝ, NumberFieldFinrankCondition_68 δ r ε B

def AckCondition_10 : Prop := ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → NumberFieldFinrankCondition_68 δ s (1 / (s + 1)) (ack 20 (s + 5))

def NumberFieldCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve g A → {w : FinitePlace F | ¬ GoodReduction g A w.1}.Finite

end Arithmetic.MilnorWood
