module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial

def IdealMvPolynomialCondition_62 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ), P.IsPrime →
    (∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 →
      ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → ι → ℂ) (w₀ : Fin d → ℂ),
        IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
        Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ P ∧
        ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ P ∩ O ⊆ Φ '' V) →
    Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk P h))

def HaveINeZeroCondition_2 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    haveI : NeZero M := ⟨hM.ne'⟩
    ∀ s, ArithmeticAbelianHeightsCondition_197 s → ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_15 g M),
      eval x (mvPolynomialInProof_444 M s) ≠ 0 →
        ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → CharZeroDerivationRankGermData g M → ℂ)
          (w₀ : Fin d → ℂ), IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
          Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ (idealMvPolynomial_15 g M) ∧
          ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ (idealMvPolynomial_15 g M) ∩ O ⊆ Φ '' V

def NeZeroOfNatCondition : Prop :=
  ∀ (g M : ℕ) [NeZero M], 4 ∣ M → ∀ v : (Fin g → Fin 2) × (Fin g → Fin 2),
    ∃ u : (Fin g → Fin 4) × (Fin g → Fin 4), (∀ j, (u.1 j : ℕ) % 2 = v.1 j ∧
      (u.2 j : ℕ) % 2 = v.2 j) ∧ X (ofNatInProof M u) ∉ idealMvPolynomial_15 g M

end Arithmetic.AbelianHeights
