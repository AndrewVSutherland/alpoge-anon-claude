module
public import P.FaltingsHeightBounds.SmoothModels.SmoothModel

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open NumberField IsDedekindDomain Module

def ERealFinrankCondition_2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IntermediateFieldAlgebraicClosure_2 C fun K _ _ _ m H => m.eReal ≤ ((finrank ℚ K * H : ℝ) : EReal)

def IntermediateFieldAlgebraicClosure : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : TopFormModel K A.functionField A.dim), A.dim = g ∧
    A.MatrixDimCondition_2 ∧ (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) ∧ m.Regular ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : AbelianVariety L)
      (ψ : A.functionField →+* A'.functionField), IsCompositum a (algebraMap K _) (algebraMap L _) ψ

end Arithmetic.AbelianHeights.Neron
