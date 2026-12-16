import P.FaltingsHeightBounds.HeightConjectureDefs.FoundationsLemmas5
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableAddSubgroupCondition
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.FinsuppEquivFunOnFinite

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

def MatrixSiegelCondition_26 (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
    ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (idealMvPolynomial_3 L i τ M) = idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
        (ε : CharZeroDerivationRankGermData g M → ℂ) (κ : ℂ), SiegelImpl τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          idealMvPolynomial_3 L i τ M = idealMvPolynomial_7 L s τ' M σ ε ∧
          (fun c => ε c * expInProof M τ' (σ c)) = κ • (s ∘ y)

def factorialInProof_23 (g : ℕ) : ℕ := factorialInProof g * factorialInProof_6 g

def FactorialCondition_10 : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, factorialInProof_23 g ∣ M → MatrixSiegelCondition_26 g M ∧ MatrixSiegelCondition_10 g M hM

variable {g : ℕ}

noncomputable def inlInProof_28 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (ofRealIdentity (nNeValuation M l).1 ⬝ᵥ ofRealIdentity (nNeValuation M l).2) * inlInrTerm true Ω z (nNeValuation M l) (.inl (.inl true))

noncomputable def inlInProof_22 (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) : ℂ :=
  inlInProof_28 M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end ExplicitAbelianVarieties
