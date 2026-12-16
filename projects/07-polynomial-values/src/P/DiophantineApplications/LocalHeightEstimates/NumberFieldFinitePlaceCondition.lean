module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.SpaceDetIdentityCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.LocalImpl
open Polynomial NumberField Module Arithmetic.SuperellipticCurves.Frame

def NumberFieldNatDegreeCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), natDegreeInProof_3 g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (natDegreeInProof_14 w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * logHeightNatDegree g =
      ∑ v : InfinitePlace F, v.mult * Real.log (natDegreeInProof_14 v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (natDegreeInProof_14 w.1 g)

def NumberFieldSupportCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def NumberFieldSupportCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def NumberFieldFinitePlaceCondition_54 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end Arithmetic.SuperellipticCurves.Frame.LocalImpl
