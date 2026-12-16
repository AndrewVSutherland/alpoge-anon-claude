module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.NumberFieldMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

def NumberFieldMvPolynomialCondition_125 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → IntermediateFieldAdjoinCondition_2 g θ ρ ω → G.ArithmeticEffectiveFormCondition_3 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.Point E × AddSubgroup (G.Point E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).subringInProof_3 σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.Point E),
          P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → P.subringInProof_3 σ → ω.heightOneSpectrumValuation_2 z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def NumberFieldMvPolynomialCondition_131 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → (∀ b, ω.Λ b = ∅) → IntermediateFieldAdjoinCondition_2 g θ ρ ω → G.ArithmeticEffectiveFormCondition_3 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.Point E × AddSubgroup (G.Point E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).subringInProof_3 σ) ∧ ∀ (P : G.Point E) (n : ℕ) (z : Fin (r + 1) → F), P.subringInProof_3 σ → n ≠ 0 →
          (n • P).SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def CorollariesLogCotangentCondition_29 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → CosetListWith G (atSum G) → NumberFieldMvPolynomialCondition_125 G'

def CorollariesLogCotangentCondition_30 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldMvPolynomialCondition_45 G → NumberFieldMvPolynomialCondition_131 G'

end Corollaries.LogCotangent
