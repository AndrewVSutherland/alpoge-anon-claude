module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def LogForms.GroupLaw.PrimeCondition_9 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.Point L) x y, n ≠ 0 → P.SrcCompatAevalIffTgtData x → (n • P).SrcCompatAevalIffTgtData y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def NumberFieldMvPolynomialCondition_71 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed → G.PrimeCondition_9 →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous σ →
    ∀ Γ Γ₀ : AddSubgroup (G.Point E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.Point E × AddSubgroup (G.Point E)), ∀ P, (P ∈ Γ ∧ P.subringInProof_3 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end Corollaries.LogCotangent
