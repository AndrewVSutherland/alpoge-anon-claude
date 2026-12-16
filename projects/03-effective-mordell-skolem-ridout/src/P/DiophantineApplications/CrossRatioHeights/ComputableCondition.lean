module
public import P.DiophantineApplications.CrossRatioHeights.ExplicitInequalitiesCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition3
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def RangeCondition_21 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, MvPolynomialIsHomogeneousCondition_76 E C → MvPolynomialIsHomogeneousCondition_34 → NumberFieldFinrankCondition_96 → NumberFieldFinrankCondition_273 →
    NumberFieldInjectiveCondition_12 50400 → NumberFieldLogCondition_28 9 → MvPolynomialIsWeightedHomogeneous_9 (rangeInProof_81 E) (rangeInProof_26 C)

def ArithmeticExplicitInequalities_25 : Prop :=
  ∀ E C : ℕ → ℕ, MvPolynomialIsWeightedHomogeneous_9 E C →
    MvPolynomialIsWeightedHomogeneous_10 (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def ArithmeticExplicitInequalities_24 : Prop := ∀ E C : ℕ → ℕ, MvPolynomialIsWeightedHomogeneous_9 E C → MvPolynomialIsWeightedHomogeneous_5

def ArithmeticExplicitInequalities_22 : Prop := ∀ E C : ℕ → ℕ, MvPolynomialIsWeightedHomogeneous_10 E C → MvPolynomialIsWeightedHomogeneous_7

def ComputableCondition_131 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (rangeInProof_73 E) ∧ Computable (rangeInProof_62 C) ∧
        Computable (rangeInProof_74 E) ∧ Computable (rangeInProof_67 C)

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl
