module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def zModExp_4 (M : ℕ) (r : ZMod M) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0

def PrimeZModCondition_39 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => dualInProof κ s τ x) ∣[(k : ℤ)] ModularGroup.T) τ = zModStdAddChar_4 (x ⬝ᵥ x) * dualInProof κ s τ x

def PrimeZModCondition_19 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    ZMODIsCoprimeCondition n κ → ∀ x : Fin 3 → ZMod p, ∃ b : ℕ → ℤ,
      (∀ τ : ℍ, Summable (fun m => ‖(b m : ℂ) * Function.Periodic.qParam p τ ^ m‖) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (expInProof_4 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def SummableHasSumCondition : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ q : ℂ, ‖q‖ < 1 →
    Summable (fun m => ‖(c m : ℂ) * q ^ m‖) ∧
      HasSum (fun m => (c m : ℂ) * q ^ m) (∏' m : ℕ, (1 - q ^ (m + 1)))

def PrimeZModCondition_38 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (dualInProof κ s τ x) ∧
      HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
        (expInProof_4 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def MatrixSiegelCondition_12 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    ZMODIsCoprimeCondition n κ → ∃ (x : Fin 3 → ZMod p) (τ : ℍ), expInProof_4 κ τ x ≠ 0

def NeZeroZModCondition : Prop :=
  ∀ (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ), 0 < τ.im →
    zModExp_4 M r (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
      ∑ t : ZMod M, ZMod.stdAddChar (r * t) * zModExp_4 M t τ

def PrimeZModCondition_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), (∀ v w, κ (v + 24 • w) = κ v) →
    ∀ (τ : ℍ) (x : Fin 3 → ZMod p), expInProof_4 κ τ x = ∑ c : Fin 3 → ZMod (24 * p),
      if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
        κ (fun i => ((c i).val : ℤ)) * ∏ i, zModExp_4 (24 * p) (c i) τ else 0

def PrimeZModCondition_26 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    ZMODIsCoprimeCondition n κ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      expInProof_4 κ (ModularGroup.S • τ) x = C * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
        ∑ y : Fin 3 → ZMod p, zModStdAddChar_4 (-2 * (x ⬝ᵥ y)) * expInProof_4 κ τ y

def PrimeZModCondition_49 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => dualInProof κ s τ x) ∣[(k : ℤ)] ModularGroup.S) τ =
        C * zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
          (dualInProof κ s τ) x

def PrimeZModCondition_32 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ), zMod_13 ρ (g * h) φ = zMod_13 ρ g (zMod_13 ρ h φ)

def PrimeZModCondition_48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (F : (Fin 3 → ZMod p) → ℍ → ℂ) (C : ℂ), (∃ x τ, F x τ ≠ 0) →
    (∀ x τ, (F x ∣[k] ModularGroup.T) τ =
      zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) (fun y => F y τ) x) →
    (∀ x τ, (F x ∣[k] ModularGroup.S) τ =
      C * zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) (fun y => F y τ) x) →
    ∀ (γ : SL(2, ℤ)) x τ, (F x ∣[k] γ) τ =
      zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

def ArithmeticVariantsCondition_86 : Prop :=
  PrimeZModCondition_39 → PrimeZModCondition_49 → PrimeZModCondition_38 → MatrixSiegelCondition_12 → PrimeZModCondition_48 → PrimeZModCondition_6

end Arithmetic.Variants.ModularFormHeights
