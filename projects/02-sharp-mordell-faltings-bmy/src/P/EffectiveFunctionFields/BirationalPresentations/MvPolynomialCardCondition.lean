module
public import P.EffectiveFunctionFields.BirationalPresentations.IdealMvPolynomialCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open MvPolynomial NumberField Module AbcStatement
open Arithmetic.modularFormCard (logDiscr)
open Arithmetic.V.EffectiveForm (ValuationCondition Bounded)

def MvPolynomialCardCondition_11 (G : ℕ → ℕ) : Prop :=
  ValuationCondition G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded s q) → PrimeSubfieldCondition_8 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J / G s →
        AevalCondition_11 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        infinitePlaceMult_2 (fun f => t (β f)) a b < J / s

end Arithmetic.CurveReduction
