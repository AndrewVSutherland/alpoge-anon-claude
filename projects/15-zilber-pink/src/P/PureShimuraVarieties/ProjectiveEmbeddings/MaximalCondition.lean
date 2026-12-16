import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2
import P.PureShimuraVarieties.ProjectiveEmbeddings.DimIsLeast
import P.PureShimuraVarieties.ProjectiveEmbeddings.Uniform

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open SiegelModularVarieties.F (isHomogeneousIdentity ModelInProof)

abbrev SubringMapsCondition {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => SiegelModularVarieties.F.Subvariety X 𝓕 Y ∧ Y ⊆ Z) W
def BinaryPolynomialIsAlgClosedCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ, ModelInProof X θ 𝒯 →
  SiegelModularVarieties.F.Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeightImpl X θ δ V → FormsNcardCondition θ c {p ∈ V | ¬ SiegelModularVarieties.F.ClosedConditionDimCondition X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, CutOutInWeightImpl X θ δ V → ∀ W, SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W → ∃ Z, CutOutInWeightImpl X θ N Z ∧ SubringMapsCondition X (isHomogeneousIdentity θ) Z W
def intCard_2 : Prop := padicAlgCl → BinaryPolynomialIsAlgClosedCondition
def SubgroupInrBoundCondition : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (subMembershipSubalgebra setInProof_3 : Set A → Prop), SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.UniformlyEncardCondition a Λ X 𝓕 𝓕' → SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕 → (∀ S, subMembershipSubalgebra S → ∀ γ, subMembershipSubalgebra (a γ '' S)) →
  (∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = SiegelModularVarieties.F.inrBound a ⊤ S) → SiegelModularVarieties.F.ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra →
    (∀ V W, SiegelModularVarieties.F.ClosedImpl X 𝓕' V → SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 V W → ∃ Y, SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V Y ∧ SiegelModularVarieties.F.inrBound a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, SiegelModularVarieties.F.ClosedImpl X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W → ∃ V' ∈ 𝒦, SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 (SiegelModularVarieties.F.inrBound a ⊤ V') (SiegelModularVarieties.F.inrBound a ⊤ W)) ∧
    (∀ Z W, SiegelModularVarieties.F.ClosedImpl X 𝓕' Z → SiegelModularVarieties.F.Subvariety X 𝓕 W → SubringMapsCondition X 𝓕' Z (SiegelModularVarieties.F.inrBound a ⊤ W) → SubringMapsCondition X 𝓕 Z W) ∧
    ∀ Z W, SiegelModularVarieties.F.ClosedImpl X 𝓕 Z → SubringMapsCondition X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), SubringMapsCondition X 𝓕' (SiegelModularVarieties.F.inrBound a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (SiegelModularVarieties.F.inrBound a ⊤ W)
def SubmoduleMatrixBaseCondition_3 : Prop := SiegelModularVarieties.F.submoduleMatrix → SubgroupInrBoundCondition
def BaseCutOutInWeightCondition : Prop := ∀ (D : Dt) Γ (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, DimCondition D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, CutOutInWeightImpl D.X θ N Z →
    MvPolynomialEvalCondition_9 D.L D.y₀ Γ C (fixedFieldMemIcc Γ (Z ∩ ⋂ q ∈ s, arithmeticAction (γ q).1 '' Z))
def MaximalCondition : Prop := padicAlgCl → SubMembershipIsFormCondition → BaseCutOutInWeightCondition

end PureShimura.ProjectiveEmbedding
