import P.PointedCurveHeights.CurvesDiscsAndForms.MarkedReduction
import P.PointedCurveHeights.CurvesDiscsAndForms.NestedBound

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsDivisorDisc (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1

def DivisorReduction (g : ℕ) (I : Ideal A) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def DivisorHeightLe (g : ℕ) (I : Ideal A) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def DivisorHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A) (S : Finset (FinitePlace F)), IsPointedCurve g A → I ≠ ⊥ → I.IsRadical →
    finrank F (A ⧸ I) = n → (∀ w ∉ S, DivisorReduction g I w.1) →
      DivisorHeightLe g I ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def ArithmeticCondition_259 : Prop := ∀ g n r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, DivisorHeightAt g n r ε B

def PairHeightWith (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt g n s (1 / (s + 1)) (G s) ∧ DivisorHeightAt g n s (1 / (s + 1)) (G s)

def AckCondition_5 : Prop := PairHeightWith fun s => ack 19 (s + 5)

def PairHeightDiagonal : Prop := Computable (nestedBound 23) ∧ PairHeightWith (nestedBound 23)

end Arithmetic.MilnorWood
