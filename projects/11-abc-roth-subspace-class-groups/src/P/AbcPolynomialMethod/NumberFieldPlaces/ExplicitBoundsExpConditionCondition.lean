import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith2
import P.AbcPolynomialMethod.ExplicitFieldCounting.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NumberFieldPlaces.NumberFieldPlaceCondition
import P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition

section

noncomputable section
namespace Arithmetic.V.PadicNormVectorTheory
open NumberField Module AbcStatement Polynomial Matrix
open Fintype (card)

def adjugateEqPerm {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def InfinitePlaceFinitePlaceCondition_2 {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, adjugateEqPerm μ (a w) ≠ 0) →
    (∀ w, adjugateEqPerm μ (b w) ≠ 0) → Arithmetic.V.infinitePlaceMult (adjugateEqPerm μ) (fun I k => f (I k)) a b ≤ V

def CharZeroIsAlgClosedCondition_38 {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def SingleSubmoduleCondition_2 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, adjugateEqPerm ν (b q) ≠ 0) → ∑ᶠ q, Real.log (ExplicitBounds.PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (adjugateEqPerm ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def ExpCondition_21 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (inlStrictBound_2 : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → InfinitePlaceFinitePlaceCondition_2 f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ inlStrictBound_2 v = inlStrictBound_2 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ CharZeroIsAlgClosedCondition_38 M f μ (v - v')

def NumberFieldFinrankCondition_134 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, ExplicitBounds.CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, ExplicitBounds.CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def ExplicitBoundsExpConditionCondition : Prop := ExplicitBounds.PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition → ExplicitBounds.PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition → SingleSubmoduleCondition_2 → ExpCondition_21

end Arithmetic.V.PadicNormVectorTheory
