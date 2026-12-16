import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSupportMonomialCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (S S' : A.M.Sub Unit), A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases S' →
    A.asIdealEqP S + A.asIdealEqP S' + A.B.withZeroMultiplicative S S' - 4 ≤ A.asIdealEqP (S ⊔ S') + A.asIdealEqP (S ⊓ S')

def SubSummableCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (S S' : A.M.Sub Unit), A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.relGrpOver_2 ℓ S S'

def PrimesSubCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases S' →
    A.B.grpOverPrimes q S n + A.B.grpOverPrimes q S' n - A.B.relGrpOver_2 q S S' ≤ A.B.grpOverPrimes q (S ⊔ S') n + A.B.grpOverPrimes q (S ⊓ S') n

def SubStepCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y : A.M.F) (R : ℕ), BinaryForms.IsIntegerStepWithin y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
