module
public import P.ThetaNullHeights.SiegelMatrices.Positivity

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module

def NumberFieldMvPolynomialCondition_95 : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, Bounded s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def MvPolynomialMatrixCondition_2 : Prop := ∀ (g M s : ℕ) (R : CharZeroDerivationRankGermData g M → EvenCarrier g M →
    EvenCarrier g M → CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ),
  BoundedDegreeIsWeightedHomogeneous s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ E₀ : Fin g → EvenCarrier g M,
  matrixDet_5 M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : CharZeroDerivationRankGermData g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * expInProof M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) fun b =>
      κ * expInProof M τ b) (R a e e' c) *
    (μ * (κ * expInProof M τ c) + ∑ j, ∑ k, B j k * prodCexp {j, k} M τ 0 c) = 0) → B = 0

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
