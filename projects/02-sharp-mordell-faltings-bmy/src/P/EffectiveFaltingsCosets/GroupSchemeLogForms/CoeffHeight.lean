module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → P.subringInProof_3 σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 σ) ∨
        logHeight z ≤ A g * (ω.heightOneSpectrumValuation_2 z + ∑ i, coeffHeight (ρ i) + ∑ i, coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent
