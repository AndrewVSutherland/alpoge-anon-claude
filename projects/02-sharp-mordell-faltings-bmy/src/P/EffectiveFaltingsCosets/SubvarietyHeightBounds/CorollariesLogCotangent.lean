module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def NumberFieldMvPolynomialCondition_110 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → IntermediateFieldAdjoinCondition_2 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), Homogeneous σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.Point E),
      P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → P.subringInProof_3 σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 σ) ∨
        logHeight z ≤ A g * (ω.heightOneSpectrumValuation_2 z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_93 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → IntermediateFieldAdjoinCondition_2 g θ ρ ω →
    (∀ j l, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.Point E),
      P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → Q.SrcCompatAevalIffTgtData (fun l => algebraMap F' E (y l)) → (P - Q).subringInProof_3 σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).subringInProof_3 σ) ∨
        logHeight z ≤ A g * (ω.heightOneSpectrumValuation_2 z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def corollariesLogCotangent (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end Corollaries.LogCotangent
