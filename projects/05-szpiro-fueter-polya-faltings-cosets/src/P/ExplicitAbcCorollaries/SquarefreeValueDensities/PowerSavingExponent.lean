module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

def powerSavingExponent (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def CastRingHomSeparableCondition_16 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((subalgebraEnd_4 f S).map (Int.castRingHom ℚ)).Separable

def SubalgebraEndNatDegreeCondition : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (subalgebraEnd_4 f S).natDegree = S.card * f.natDegree

def SubalgebraEndEvalCondition : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (subalgebraEnd_4 f S).eval m = ∏ s ∈ S, f.eval (m + s)

def CardLogCondition_2 : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((subalgebraEnd_4 f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def CorollariesEvalCondition : Prop := ∀ (g : ℤ[X]) (a : ℤ), Corollaries.rangeNatDegree g a 1 = g.eval a

def PrimeAbcStatementCondition : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    AbcStatement.naturalRadical (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def CastRingHomSeparableCondition_18 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    NatDegreeCastRingHomCondition (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((subalgebraEnd_4 f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ powerSavingExponent f.natDegree A →
      ¬ (EvalPrimeCondition f m ∧ EvalPrimeCondition f (m + s) ∧ EvalPrimeCondition f (m + t))

end Arithmetic.PolynomialAbcCorollaries
