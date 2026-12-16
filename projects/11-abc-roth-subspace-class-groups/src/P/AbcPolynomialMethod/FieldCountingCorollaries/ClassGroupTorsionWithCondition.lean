import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open Arithmetic Arithmetic.Variants Arithmetic.Variants.ExplicitInequalities Arithmetic.Variants.ExplicitInequalities.Torsion CountingFields

def UnramifiedOutsideWithCondition : Prop :=
  ∀ C : ℕ → ℕ → ℕ, CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldPrimeCondition_6 → AtMostFinrankCondition C → UnramifiedOutsideWith
      (arithmeticVariants_10 C)

def UnramifiedOutsideWithDiscriminant : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideWith C → DiscriminantMultiplicityWith C

def DiscriminantMultiplicityWithNearly : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityWith C → NearlyLinearWith C

def UnramifiedOutsideWithMalleUpper : Prop :=
  ∀ C : ℕ → ℕ → ℕ, CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.SubfieldsPrimeCondition → UnramifiedOutsideWith C → MalleUpperWith
      C

def UnramifiedOutsideWithRangeCondition : Prop := ∀ C : ℕ → ℕ → ℕ, CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldAlgebraMapCondition_2 →
    CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CharZeroFiniteDimensionalCondition_3 →
  UnramifiedOutsideWith C → NumberFieldFinrankCondition_207 (rangeInProof_29 C)

def ClassGroupTorsionWithCondition : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, NumberFieldFinrankCondition_207 C → ClassGroupTorsionWith C

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
