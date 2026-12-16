module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition3
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.PolynomialAbcCorollaries

def arithmeticExplicitInequalities_18 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def arithmeticExplicitInequalities_37 (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def arithmeticExplicitInequalities_20 (r H A : ℕ) : ℕ := arithmeticExplicitInequalities_37 (2 * H + 2) (arithmeticExplicitInequalities_18 r H A)

def CoeffAevalCondition_2 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def CastRingHomSeparableCondition_29 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((subalgebraEnd_4 f S).map (Int.castRingHom ℚ)).Separable

def CoeffCardCondition : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((subalgebraEnd_4 f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def LogCondition_23 : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (arithmeticExplicitInequalities_18 r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (arithmeticExplicitInequalities_18 r H A)

def CastRingHomSeparableCondition_41 : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    NatDegreeCastRingHomCondition (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((subalgebraEnd_4 f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, arithmeticExplicitInequalities_18 f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ powerSavingExponent f.natDegree A → ¬ (EvalPrimeCondition f m ∧ EvalPrimeCondition f (m + s) ∧ EvalPrimeCondition f (m + t))

open scoped Classical in
def IccCardCondition_2 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (arithmeticExplicitInequalities_37 l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def ArithmeticExplicitInequalities_8 : Prop := CastRingHomSeparableCondition_49 arithmeticExplicitInequalities_20

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
