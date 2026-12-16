import P.MixedShimuraVarieties.CutOutByForms.ElimRed
import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion SubmoduleCompletionPairIdentityData MatrixCondition_22)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5)
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (isHomogeneousIdentity)

section
variable {n : ℕ} (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (Γ : Subgroup (memPts n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (subMembershipSubalgebra : Set P → Prop) (σ : MatrixMvPolynomialCondition n ℂ → P)
def inrBound (W : Set (MatrixMvPolynomialCondition n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, IdealIndRenameBindData (Θ (σ μ)) (Θ p)}
structure submoduleInProof_31 : Prop where
  mem : Set.MapsTo σ (hermitianDomain D μ₀) X
  sep : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, IdealIndRenameBindData (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  mvPolynomialEqAeval_2 : (∀ S, MixedShimura.Special D.numberFieldEqOne μ₀ Γ S → subMembershipSubalgebra (inrBound X Θ σ S)) ∧
    ∀ Z ⊆ inrBound X Θ σ (hermitianDomain D μ₀), subMembershipSubalgebra Z → ∃ S, MixedShimura.Special D.numberFieldEqOne μ₀ Γ S ∧ Z = inrBound X Θ σ S
def MvPolynomialIsHomogeneousCondition_2 (c : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight D.numberFieldEqOne μ₀ Γ δ V → MvPolynomialEvalCondition_5 X Θ Set.univ (c δ) (inrBound X Θ σ V)
def mvPolynomialInProof_6 (c : ℕ → ℕ) : Prop := ∀ δ Z, MvPolynomialEvalCondition_5 X Θ Set.univ δ Z → CutOutInWeight D.numberFieldEqOne μ₀ Γ (c δ) {μ ∈ hermitianDomain D μ₀ | σ μ ∈ Z}
def ModelCondition_15 : Prop := ∀ x ∈ grImpl D.L D.w ℚ 0, (∀ v ∈ grImpl D.L D.w ℚ 1 ∪ grImpl D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def ModelSubmoduleCondition_7 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 subMembershipSubalgebra σ b (c c' : ℕ → ℕ), MixedShimura.DimCondition D μ₀ Γ →
  SiegelModularVarieties.F.ModelInProof X Θ 𝒯 → SiegelModularVarieties.F.ClosedConditionIsLeastCondition X (isHomogeneousIdentity Θ) subMembershipSubalgebra → submoduleInProof_31 D μ₀ Γ X Θ subMembershipSubalgebra σ → ContainsSpecialLinearImpl b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  MvPolynomialIsHomogeneousCondition_2 D μ₀ Γ X Θ σ c → mvPolynomialInProof_6 D μ₀ Γ X Θ σ c → UnivSubmoduleCondition X Θ subMembershipSubalgebra c' → OptimalBound D.numberFieldEqOne μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def SubmoduleSymCondition_2 : Prop := ValuationSubringCondition_4 fun _ D μ₀ _ r B _ e M _ _ Θ Γ => SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) ∧ submoduleInProof_31 D μ₀ Γ (B.X r) Θ (subMembershipSubalgebra M ⊥) e.σ ∧
  ∀ c, ConstantFamilyImpl e Θ M Γ c → MvPolynomialIsHomogeneousCondition_2 D μ₀ Γ (B.X r) Θ e.σ c ∧ mvPolynomialInProof_6 D μ₀ Γ (B.X r) Θ e.σ c
def SubringCondition_26 : Prop := SubringBaseCondition → MinpolyIdentityFinrankCondition → AddSubgroupMatrixCondition → BaseMatrixCondition → ModelSubmoduleCondition_7 → SubmoduleSymCondition_2 → IsAlgClosedIntermediateField → OneCardCondition → MonotoneConstantFamilyCondition → ∀ S, MatrixMonotoneCondition S → SubgroupPtsCondition_2
def SubringContainsSpecialLinear_8 (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : Prop := ∀ g r M R (B : SubmoduleFinAttributeCandData g), MixedSiegelBounds.subringInProof 9 g M → MixedSiegelBounds.repEqTop g r M R → genSubgroupEquiv B R →
  UnivSubmoduleCondition (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (subMembershipSubalgebra M ⊥) fun δ => F (δ + R)
def ExplicitConstantsFormCondition : Prop := SubringBaseCondition_2 → ModelSubmoduleCondition_7 → SubmoduleSymCondition_2 → IsAlgClosedIntermediateField → OneCardCondition → ∀ F S, SubmoduleCompletionPairIdentityData F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) → PureShimuraBounds.ExplicitInequalitiesImpl F S →
  SubmoduleCardCondition_8 F → FactorialCardCarrierCondition F → SubringConstantFamilyCondition F S → SubringContainsSpecialLinear_8 F S → EffectiveBound

section
variable {n g r g' : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) (τ : MatrixMvPolynomialCondition B.D.n ℝ → Pt g')
def mvPolynomialPolynomial_3 (μ : MatrixMvPolynomialCondition n ℂ) : Pt ((g + g') + (r + 0)) := OptimalSubvarieties.boundedDegreeMembership (e.σ μ).1 (show Pt (g' + 0) from τ (e.σ μ).2)
def FrameCondition (M : ℕ) (Γ : Subgroup (memPts n)) : Prop := MixedShimura.DimCondition D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ, ∃ δ' ∈ SiegelModularVarieties.adjoinLeSubmodule g' M, PureShimuraBounds.B.IsNeronIsProperCondition τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def IsAlgClosedIsTranscendenceBasis (Q : ∀ (n : ℕ) (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) (_ : RankMatrixCondition D μ₀ r B 𝔲) (g' : ℕ),
    (MatrixMvPolynomialCondition B.D.n ℝ → Pt g') → ℕ → ℕ → Prop) : Prop :=
  MvPolynomialSubringCondition_3 fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition B.D.L B.D.y₀ g' m) τ q M R, AevalIffMatrixCondition e R → MatrixCondition_22 c R → PureShimuraBounds.B.KInProof c τ → 0 < q → q ≤ R →
    PureShimuraBounds.B.LocPosCondition c q → MixedSiegelBounds.subringInProof 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def SubringCharZeroCondition : Prop := MvPolynomialSubringCondition_3 fun _ D _ g _ B _ e => ModelCondition_15 D → ∀ R, AevalIffMatrixCondition e R → ∃ (m : ℕ) (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition B.D.L B.D.y₀ g m), MatrixCondition_22 c (F R)
def MatrixMorGtCondition : Prop := IsAlgClosedIsTranscendenceBasis fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, FrameCondition e τ M Γ ∧ Index D μ₀ Γ (F (R + M)) ∧
  submoduleInProof_31 D μ₀ Γ (OptimalSubvarieties.detEqUniv (g + g') (r + 0)) (OptimalSubvarieties.co M) (OptimalSubvarieties.matrixInProof_45.FinModelModelPData M) (mvPolynomialPolynomial_3 e τ)
def MvPolynomialSubmoduleCondition_6 : Prop := IsAlgClosedIsTranscendenceBasis fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, FrameCondition e τ M Γ →
  mvPolynomialInProof_6 D μ₀ Γ (OptimalSubvarieties.detEqUniv (g + g') (r + 0)) (OptimalSubvarieties.co M) (mvPolynomialPolynomial_3 e τ) fun δ => F (δ + R + M)
def SubmoduleMatrixCondition_16 : Prop := IsAlgClosedIsTranscendenceBasis fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, FrameCondition e τ M Γ → submoduleInProof_31 D μ₀ Γ (OptimalSubvarieties.detEqUniv (g + g') (r + 0)) (OptimalSubvarieties.co M) (OptimalSubvarieties.matrixInProof_45.FinModelModelPData M) (mvPolynomialPolynomial_3 e τ) →
  MvPolynomialIsHomogeneousCondition_2 D μ₀ Γ (OptimalSubvarieties.detEqUniv (g + g') (r + 0)) (OptimalSubvarieties.co M) (mvPolynomialPolynomial_3 e τ) fun δ => F (δ + R + M)
def MatrixSubmoduleCompletionCondition : Prop := ModelSubmoduleCondition_7 → IsAlgClosedIntermediateField → OneCardCondition → PureShimuraBounds.B.CardConditionSubmonoidEndCondition_2 → OptimalSubvarieties.matrixInProof_45.SubringAevalIdentityCondition → ∀ F, submoduleCompletion F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 11 R) →
  SubmoduleCardCondition_8 F → SubringCharZeroCondition F → MatrixMorGtCondition F → MvPolynomialSubmoduleCondition_6 F → SubmoduleMatrixCondition_16 F → SubgroupPtsCondition_3
end MixedShimuraBounds
