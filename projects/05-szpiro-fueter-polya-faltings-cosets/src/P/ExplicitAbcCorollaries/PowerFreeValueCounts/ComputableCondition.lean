module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities4
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscr
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def PowerFreeCountPowerSaving (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree (A f.natDegree) / 2)

def arithmeticExplicitInequalities_12 (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def minDiscr_4 (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  arithmeticExplicitInequalities_45 arithmeticExplicitInequalities_20 minDiscr_3 r H k (arithmeticExplicitInequalities_12 T r)

def ComputableCondition_50 : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => minDiscr_3 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def ComputableCondition_68 : Prop := Computable fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_20 x.1 x.2.1 x.2.2

def ComputableCondition_77 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => minDiscr_4 T x.1 x.2.1 x.2.2

def ComputableCondition_86 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (arithmeticExplicitInequalities_5 T) ∧ Computable (arithmeticExplicitInequalities_12 T)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
