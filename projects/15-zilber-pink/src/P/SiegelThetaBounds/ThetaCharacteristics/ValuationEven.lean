import P.SiegelModularVarieties.LieNormalizers.Base

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix
variable {g : ℕ}

abbrev LtImpl (g : ℕ) := idealMvPowerSeries_2 g → ℤ
def aevalIdentity_2 (a b : LtImpl g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def relIndexIdentity (m : idealMvPowerSeries_2 g → Fin 2) : LtImpl g := fun i => ((m i : ℕ) : ℤ)
def mvPolynomialPolynomial_3 (n : LtImpl g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure EvenAevalIdentityValuationData {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : LtImpl g → F) : Prop where
  z0 : ζ 0 = 1
  addLePow_4 : ∀ a b, ζ (a + b) = ζ a * ζ b
  hPowIdentity_5 : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  mapsToIdentity : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * mvPolynomialPolynomial_3 n + 2 * h * aevalIdentity_2 n a) * u a
  cardEqSum : ∃ s : (idealMvPowerSeries_2 g → Fin 2) → ℤ, ∀ a b c d y : LtImpl g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : idealMvPowerSeries_2 g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * aevalIdentity_2 y (relIndexIdentity m)) *
      (u (a + y + h • relIndexIdentity m) * u (b + y + h • relIndexIdentity m) * u (c + y + h • relIndexIdentity m) * u (d + y + h • relIndexIdentity m))
def subgroupInProof_19 {F : Type} [CommRing F] (h : ℤ) (u : LtImpl g → F) : Prop := ∀ a, ∃ m : LtImpl g, u (a + h • m) ≠ 0
def SubgroupCondition {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def matrixInProof_49 (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def submoduleInProof_74 (h : ℕ) (τ : Pt g) (a : LtImpl g) : ℂ := polynomialMvPolynomial τ fun i => (a i : ℚ) / (2 * h)
def MatrixSubmoduleCondition_2 : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ pNeEval g, EvenAevalIdentityValuationData h (matrixInProof_49 h) (submoduleInProof_74 h τ) ∧ subgroupInProof_19 h (submoduleInProof_74 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : LtImpl g → F) (a : LtImpl g) : Prop := ∀ m : LtImpl g, v (u (a + h • m)) ≤ v (u a)
def ValuationCondition (v : Valuation F Γ) (l : ℤ) (u : LtImpl g → F) : Prop :=
  ∀ c : LtImpl g, v (u (l • c)) ≤ 1 ∧ ∃ m : LtImpl g, v (u (l • c + (2 * l) • m)) = 1
def ValuationCondition_2 (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end SiegelModularVarieties.GaloisOrbitLemmas
