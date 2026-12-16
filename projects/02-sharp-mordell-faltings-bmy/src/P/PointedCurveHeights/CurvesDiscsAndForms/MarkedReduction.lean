import P.PointedCurveHeights.CurvesDiscsAndForms.IsDisc

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsMarkedDisc (g : ℕ) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1

def MarkedReduction (g : ℕ) (χ : Fin n → A →ₐ[F] F) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    ∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1

def MarkedHeightLe (g : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def MarkedHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)), IsPointedCurve g A →
    Function.Injective χ → (∀ w ∉ S, MarkedReduction g χ w.1) →
      MarkedHeightLe g χ ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def ArithmeticCondition_334 : Prop := ∀ g n r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, MarkedHeightAt g n r ε B

end Arithmetic.MilnorWood
