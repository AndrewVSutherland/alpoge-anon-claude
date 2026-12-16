import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith
import P.AbcPolynomialMethod.ExplicitFieldCounting.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open Arithmetic Arithmetic.Variants Arithmetic.Variants.ExplicitInequalities Arithmetic.Variants.ExplicitInequalities.Torsion NumberField Module

def NumberFieldFinrankCondition_360 (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def ExpCardCondition_4 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def explicitBoundsCountingFieldsBounds (n : ℕ) : ℕ := 2 * (n + 1) + DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 (n + 1)

def coreInProof_37 (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def CoreCondition_12 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_9 →
  NumberFieldFinrankCondition_360 c → ExpCardCondition_4 J₀ → AtMostFinrankCondition (coreInProof_37 c J₀)

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
