module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def PrimeZModCondition_59 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * matrixModularForm τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ subringInProof_6 p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def CorollariesCondition_425 : Prop := HasSumPeriodicCondition_2 → PrimeZModCondition_59

def PrimeZModCondition_57 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : subringInProof_6 p →+* K)
      (u : (Fin 3 → ZMod p) → subringInProof_6 p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, zMod_13 ρ (g * γ) (fun y => (zMod_42 n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = matrixModularForm τ a + matrixModularForm τ b → φ y = matrixModularForm τ a * matrixModularForm τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, zMod_13 ρ g (expInProof_4 κ τ) ≠ 0

def ArithmeticConditionCondition_91 : Prop :=
  PrimeZModCondition_6 → ArithmeticCondition_13 → PrimeZModCondition_59 → PrimeZModCondition_20 → HasSumPeriodicCondition_2 →
    NumberFieldHeightOneSpectrum_40 → AbsoluteValueIsNonarchimedean_5 → PrimeSubfieldCondition_31 → PrimeZModCondition_57

def CorollariesCondition_276 : Prop :=
  PrimeZModCondition_57 → PrimeAddCharCondition_4 → PrimeZModCondition_6 → PrimeZModCondition_41

end Corollaries
