module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_9
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem homogeneousElim {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) (hσ : Homogeneous σ) :
    Homogeneous (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def restrictImpl (ω : LogForms ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : LogForms (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  radial L _ _ x hx := ω.radial L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem aevalCondition_8 {ω : LogForms ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (restrictImpl ω σ).AevalCondition o x) : ω.AevalCondition o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem restrictInProof_29 {ω : LogForms ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.ValuationIdentityElimCondition) :
    (restrictImpl ω σ).ValuationIdentityElimCondition :=
  fun L _ _ o x hx D hD => h L o x (aevalCondition_8 hx) D hD

theorem restrictClosed {ω : LogForms ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.Closed) :
    (restrictImpl ω σ).Closed :=
  fun L _ _ o x hx a D D' => h L o x (aevalCondition_8 hx) a D D'

theorem elimRestrict [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : LogForms ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, Sized g θ (σ i)) :
    IntermediateFieldAdjoinCondition_2 g θ (Sum.elim ρ σ) (restrictImpl ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, h6Impl, h7, h8Impl⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, h6Impl, ?_, h8Impl⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_9
