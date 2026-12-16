import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Quantitative
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink
open Matrix Complex SubdomainZilberPink.ColIdentityBallData
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie toLexInProof arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR spanBound aevalIdentity_3 univSubgroup adjoinLeSubmodule MatrixZModCondition SubSubmoduleCondition IntegralIdentityLogCondition submoduleSubmodule CoreCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def matrixInProof_65 (δ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure SpanBoundBddMvPolynomialLieData (X : Set (Pt g)) (M b : ℕ) (u : Pt g → ℂ) : Prop where
  differentiableAtGtTop : OpensDifferentiableAtToMulData X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, spanBound M τ' = s • spanBound M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖spanBound M τ‖ ^ b
structure mvPolynomialInProof_2 (𝔥 : Lie g) {G : Type} [Group G] (a : G → Pt g → Pt g) (j : G → Pt g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (toLexInProof g M))) : Prop where
  existsMvPolynomialIdeal : BaseRedAlgebraMapOnFunData 𝔥 a j w
  maxIdentity : MatrixZModCondition g M 𝒯
  inlEqMvPolynomial : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, InlCondition 𝔥 a j w γ δ
  sep : ∀ δ ∈ adjoinLeSubmodule g M, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, arithmeticActionImpl δ.1 τ ∈ existsSurjectiveMapRingHom 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ existsSurjectiveMapRingHom 𝔥,
    a γ σ = arithmeticActionImpl δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def SubringCoreConditionCondition : Prop := ∀ g, (∀ (δ : submoduleAddSubmonoid g) τ, elimPos_3 (matrixInProof_65 δ) τ = arithmeticActionImpl δ.1 τ ∧ ofRealToBlocks (matrixInProof_65 δ) τ = den δ.1 τ) ∧
  (∀ δ : submoduleAddSubmonoid g, matrixInProof_65 δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : Pt g, elimPos_3 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, OpensDifferentiableAtToMulData (pNeEval g) (fun τ => (ofRealToBlocks u τ).det) ∧ (∀ p q, OpensDifferentiableAtToMulData (pNeEval g) fun τ => elimPos_3 u τ p q) ∧
    ∀ τ ∈ pNeEval g, elimPos_3 u τ ∈ pNeEval g ∧ ofRealIdentity (elimPos_3 u τ) = u * ofRealIdentity τ * u⁻¹ ∧
      ‖(ofRealToBlocks u τ).det‖ ^ 2 * ((elimPos_3 u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        elimPos_3 (v * u) τ = elimPos_3 v (elimPos_3 u τ) ∧ ofRealToBlocks (v * u) τ = ofRealToBlocks v (elimPos_3 u τ) * ofRealToBlocks u τ
def LieCoreConditionCondition : Prop := ∀ g (𝔥 : Lie g) τ₀, IntegralIdentityLogCondition 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : submoduleAddSubmonoid g, CoreCondition M₀ δ.1 1 →
  ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, arithmeticActionImpl δ.1 τ ∈ existsSurjectiveMapRingHom 𝔥 → matrixInProof_2 𝔥 (matrixInProof_65 δ)
def LieSymplecticGroupCondition : Prop := ∀ g (𝔥 : Lie g) τ₀, IntegralIdentityLogCondition 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, matrixInProof_2 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : submoduleAddSubmonoid g, CoreCondition N δ.1 1 → matrixInProof_2 𝔥 (matrixInProof_65 δ) → ∃ δ' : submoduleAddSubmonoid g, u * matrixInProof_65 δ = matrixInProof_65 δ' * u
def LieSubmoduleSubmoduleCondition_9 : Prop := SubringCoreConditionCondition → LieSymplecticGroupCondition → LieSubalgebraSubgroupCondition
def BijectiveFderivCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∀ b u, SpanBoundBddMvPolynomialLieData (submoduleSubmodule 𝔩 τ₀) M b u →
  Closed (submoduleSubmodule 𝔩 τ₀) (univSubgroup M) {τ ∈ submoduleSubmodule 𝔩 τ₀ | u τ = 0}
def subringConditionYPairCondition_2 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w G₀ M 𝒯, mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ formsImpl 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ SpanBoundBddMvPolynomialLieData (existsSurjectiveMapRingHom 𝔥) M b fun τ => aevalIdentity_3 M T τ * f τ ^ e
def LieMvPolynomialCondition_3 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w G₀ M 𝒯, mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ adjoinLeSubmodule g M, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = arithmeticActionImpl δ.1 τ) ∧
    ∀ h ∈ univSubgroup M, ∃ f ∈ formsImpl 𝔥 a j w Λ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f τ = 0 ↔ h τ = 0
def PtsTailGtCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w, BaseRedAlgebraMapOnFunData 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ formsImpl 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ formsImpl 𝔥 a j w Λ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ formsImpl 𝔥 a j w Γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def IsDomainHenselianLocalRingCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w G₀ M 𝒯, mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Γ) W ↔ Closed (existsSurjectiveMapRingHom 𝔥) (univSubgroup M) W ∧ inrBound a Γ W = W
def LieCondition_4 : Prop := BijectiveFderivCondition → subringConditionYPairCondition_2 → LieMvPolynomialCondition_3 → PtsTailGtCondition → IsDomainHenselianLocalRingCondition
def IsAlgClosedDenCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w, BaseRedAlgebraMapOnFunData 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ lieComap ≤ 𝔥, a γ '' existsSurjectiveMapRingHom 𝔨 = existsSurjectiveMapRingHom lieComap
def MvPolynomialExpCondition : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop), SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕 →
  SiegelModularVarieties.F.ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra → subMembershipSubalgebra S → D ⊆ S → (∀ Z Z', Closed X 𝓕 Z → Closed X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  SiegelModularVarieties.F.EmptyClosedUnionDimData D 𝓕 ∧ (∀ W, Subvariety X 𝓕 W → W ⊆ S → Subvariety D 𝓕 (W ∩ D)) ∧ chains D 𝓕 D = chains X 𝓕 S ∧
    SiegelModularVarieties.F.ClosedConditionIsLeastCondition D 𝓕 (fun Y => ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra → ClosedConditionCondition_2 D 𝓕 fun Y => ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Y = T ∩ D)
def IsAlgClosedMvPolynomialCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w G₀ M 𝒯, mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ formsImpl 𝔥 a j w ⊤, ∀ τ₀ ∈ existsSurjectiveMapRingHom 𝔥, f τ₀ ≠ 0 → ∃ k f', IsFormImpl 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def HImageDisjointAckConditionCondition : Prop := LieCoreConditionCondition → LieMvPolynomialCondition_3 → PtsTailGtCondition → IsDomainHenselianLocalRingCondition → IsAlgClosedDenCondition → MvPolynomialExpCondition → QuantitativeImpl

example {A : Type} (X : Set A) 𝓕 subMembershipSubalgebra : ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra = SiegelModularVarieties.F.ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra ∧
  AtypFinite X 𝓕 subMembershipSubalgebra = SiegelModularVarieties.F.AtypFinite X 𝓕 subMembershipSubalgebra := ⟨rfl, rfl⟩

end SubdomainZilberPink
