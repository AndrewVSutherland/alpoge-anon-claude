module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial

variable {g : ℕ}

def matrixInProof_87 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def matrixInProof_64 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (matrixInProof_87 γ τ)⁻¹

def ArithmeticAbelianHeightsCondition_3 {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def ExpCondition_9 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ expInProof M τ' = κ • expInProof M τ

def SymplecticGroupSiegelCondition (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, SiegelImpl σ → ExpCondition_9 M σ (matrixInProof_64 γ σ)

variable (g) in
def mvPolynomialMatrix_3 (M : ℕ) :
    MvPolynomial (CharZeroDerivationRankGermData g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} → ℂ) :=
  aeval fun c p => p.1 * expInProof M p.2.1 c

variable (g) in
def idealMvPolynomial_15 (M : ℕ) : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :=
  RingHom.ker (mvPolynomialMatrix_3 g M)

variable (g) in
abbrev mvPolynomialInProof_717 (M : ℕ) := MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_15 g M

def ofNatInProof (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    CharZeroDerivationRankGermData g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def ArithmeticAbelianHeightsCondition_197
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def mvPolynomialInProof_444 (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (CharZeroDerivationRankGermData g M) ℂ :=
  ∏ v, X (ofNatInProof M (s v))

end Arithmetic.AbelianHeights

