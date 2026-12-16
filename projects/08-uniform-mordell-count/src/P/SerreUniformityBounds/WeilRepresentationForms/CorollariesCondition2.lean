module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Real UpperHalfPlane Corollaries
open scoped Classical

noncomputable def expInProof_41 (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def PrimeZModCondition_43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ≤ expInProof_41 c (2 * π * τ.im / (48 * p))

def PrimeZModCondition_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    expInProof_41 c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2

def ZModExpCondition : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    expInProof_41 c β ^ 2 ≤ 4 * (1 + 1 / √β) * expInProof_41 c (2 * β)

def PrimeZModCondition_53 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖zModExp_2 c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2

def ArithmeticVariantsCondition_62 : Prop := PrimeZModCondition_43 → PrimeZModCondition_25 → ZModExpCondition → PrimeZModCondition_53

def PrimeZModCondition_36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    starRingEndInProof_2 (zModExp_2 c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def ExpRoundCondition : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def PrimeZModCondition_55 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖starRingEndInProof_2 (zModExp_2 c τ) a b‖ ≤ (∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def ArithmeticVariantsCondition_64 : Prop := PrimeZModCondition_36 → ExpRoundCondition → PrimeZModCondition_25 → PrimeZModCondition_55

def CorollariesCondition_380 : Prop := PrimeZModCondition_53 → PrimeZModCondition_55 → Corollaries.PrimeZModCondition_8

end Arithmetic.Variants.ModularFormHeights
