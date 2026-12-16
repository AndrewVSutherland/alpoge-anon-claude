module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

def elimInProof_39 (g M : ℕ) : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def elimInProof_35 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (expInProof_4 M τ) fun c => expInProof_2 M τ z c

def MvPolynomialIsWeightedHomogeneous : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) =>
          aeval (elimInProof_35 M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def ArithmeticAbelianHeightsCondition_78 : Prop :=
  MvPolynomialIsWeightedHomogeneous → MvPolynomialAevalCondition_15

end Arithmetic.AbelianHeights
