module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

def univIcc {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def aevalInProof_12 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (elimInProof_35 M τ z) G

def univIccAeval (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => univIcc M (aevalInProof_12 M τ G) fun i => ((a i : ℕ) : ℤ)

def MvPolynomialMatrixCondition_10 : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l) → SiegelImpl τ →
    univIccAeval M l τ G = 0 → aevalInProof_12 M τ G = 0

def MvPolynomialIsWeightedHomogeneous_2 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} => univIccAeval M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def ArithmeticAbelianHeightsCondition_347 : Prop :=
  MvPolynomialFrameCondition → MvPolynomialMatrixCondition_10 → MvPolynomialIsWeightedHomogeneous_2 → MvPolynomialIsWeightedHomogeneous

end Arithmetic.AbelianHeights
