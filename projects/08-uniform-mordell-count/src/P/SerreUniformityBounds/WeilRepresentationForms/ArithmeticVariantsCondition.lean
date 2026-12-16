module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def factorialZMod (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (m : ℕ) : ℂ :=
  if m = 0 then
    (if a 0 = 0 then -((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
      ZMod.stdAddChar (-(a 1 * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ) else 0)
  else ((p : ℂ) ^ k * (k - 1).factorial)⁻¹ * ∑ d ∈ m.divisors, ((m / d : ℕ) : ℂ) ^ (k - 1) *
    ((-1) ^ k * (if (d : ZMod p) = a 0 then ZMod.stdAddChar (a 1 * ((m / d : ℕ) : ZMod p)) else 0) +
      if (d : ZMod p) = -a 0 then ZMod.stdAddChar (-(a 1 * ((m / d : ℕ) : ZMod p))) else 0)

def PrimeZModCondition_45 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) k, ∀ τ,
    (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0

def PrimeZModCondition_34 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (b : ZMod p), 2 ≤ k →
    ∑' n : ℤ, (if (n : ZMod p) = b then ((n : ℂ) ^ k)⁻¹ else 0) =
      (2 * π * Complex.I) ^ k * (-((p : ℂ) * k.factorial)⁻¹ * ∑ s : ZMod p,
        ZMod.stdAddChar (-(b * s)) * (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ))

def PrimeZModCondition_22 : Prop :=
  ∀ (p k d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ), 2 ≤ k → 0 < d →
    HasSum (fun r : ℕ => (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
        ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r))
      (∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0)

def PrimeZModCondition_42 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ), 3 ≤ k →
    HasSum (fun m => factorialZMod p k a m * Function.Periodic.qParam p τ ^ m)
      (((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
        if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0)

def ArithmeticVariantsCondition_69 : Prop := PrimeZModCondition_34 → PrimeZModCondition_22 → PrimeZModCondition_42

def PrimeZModCondition_40 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
    ∀ (a : Fin 2 → ZMod p) (m : ℕ), σ (factorialZMod p k a m) = factorialZMod p k ![a 0, t * a 1] m

def ArithmeticVariantsCondition_74 : Prop := PrimeZModCondition_45 → PrimeZModCondition_42 → PrimeZModCondition_40 → PrimeZModCondition_11

end Arithmetic.Variants.ModularFormHeights
