module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

def IsPowerFree (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def powerFreeCount (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | IsPowerFree k (f.eval ((m : ℕ) : ℤ))}.card

def rootCountMod (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def iccEval (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def powerFreeDensity (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k

def EvalPrimeCondition (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def heightOneSpectrumValuation_4 (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | EvalPrimeCondition f m}.card

def subalgebraEnd_4 (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def NatDegreeCastRingHomCondition (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.rangeNatDegree g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree g a b).natAbs)

end Arithmetic.PolynomialAbcCorollaries
