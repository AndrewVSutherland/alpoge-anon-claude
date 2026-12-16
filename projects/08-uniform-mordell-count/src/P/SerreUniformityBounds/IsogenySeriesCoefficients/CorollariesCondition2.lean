module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ArithmeticConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def zMod_42 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def PrimeZModCondition_52 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : subringInProof_6 p →+* K)
      (u : (Fin 3 → ZMod p) → subringInProof_6 p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, zMod_13 ρ (g * γ) (fun y => (zMod_42 n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, zMod_13 ρ g (expInProof_4 κ τ) ≠ 0

def ArithmeticConditionCondition_84 : Prop := PrimeZModCondition_6 → ArithmeticCondition_13 → PrimeZModCondition_52

def CorollariesCondition_537 : Prop :=
  PrimeZModCondition_52 → PrimeAddCharCondition_5 → PrimeZModCondition_6 → PrimeZModCondition_31

def CorollariesCondition_554 : Prop := PrimeZModCondition_52 → PrimeAddCharCondition_3 → PrimeZModCondition_6 → PrimeZModCondition_16

end Corollaries
