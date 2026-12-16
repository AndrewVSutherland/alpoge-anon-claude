module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def cexpInProof (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def prodInProof (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def prodCexp_2 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, prodInProof s (fun j => n j + a j) * cexpInProof τ z fun j => n j + a j

def prodCexp_3 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, prodInProof s (fun j => u j + M * k j) * cexpInProof τ z fun j => u j + M * k j

def prodCexp (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) : ℂ :=
  prodCexp_2 s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def hermiteInProof (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def SiegelCondition (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  SiegelImpl τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def ArithmeticAbelianHeightsCondition_47 {M : ℕ} (c : CharZeroDerivationRankGermData g M) (s : CharZeroDerivationRankGermData g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def ArithmeticAbelianHeightsCondition_36 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) : Prop :=
  ∀ s, ArithmeticAbelianHeightsCondition_47 (σ s) s

def expInProof_27 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) : ℂ :=
  ∏ s, expInProof M τ (σ s)

end Arithmetic.AbelianHeights
