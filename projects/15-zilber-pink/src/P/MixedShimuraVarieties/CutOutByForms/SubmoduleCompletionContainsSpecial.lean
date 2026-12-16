import P.MixedShimuraVarieties.CutOutByForms.Model
import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion SubmoduleCompletionPairIdentityData ElimCardValuationSubringCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
def subalgebraInProof_5 {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := ElimCardValuationSubringCondition R fun z => ∃ p ∈ W, IdealIndRenameBindData (Θ p) z
def DifferentiableCondition_2 : Prop := ∀ (κ : Type) [Fintype κ] R, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), AlgImpl R η → (∀ P ∈ 𝓔, TotalDegreeCondition R P) →
    ElimCardValuationSubringCondition (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, ElimCardValuationSubringCondition R C → ∃ η, AlgImpl (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, TotalDegreeCondition (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def IdealMvPolynomialCondition_18 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → MixedShimura.DimCondition D μ₀ Λ → MixedShimura.DimCondition D μ₀ Γ →
  OptimalSubvarieties.Closed (hermitianDomain D μ₀) (forms D μ₀ Γ) V → OptimalSubvarieties.Closed (hermitianDomain D μ₀) (forms D.numberFieldEqOne μ₀ Λ) V ∧
    ∀ W, OptimalWithin D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, OptimalWithin D.numberFieldEqOne μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def submoduleZModIdentity : Prop := ∀ g r M R (B : SubmoduleFinAttributeCandData g), MixedSiegelBounds.subringInProof 9 g M → MixedSiegelBounds.repEqTop g r M R → genSubgroupEquiv B R → let Θ := intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, IntegralIdentityLogCondition l x → SubmoduleFinAttributeCandData.TotalDegreeCondition l R → subalgebraInProof_5 Θ (F R) (fixedFieldMemIcc M (submoduleSubmodule l x))) ∧ ∀ V, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity Θ) V → subalgebraInProof_5 Θ R V →
    {W | SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) V W}.Finite ∧ {W | SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) V W → subalgebraInProof_5 Θ (F R) W
def SubringFrameCondition : Prop := SubringBaseCondition_2 → RelationTransGenCondition (fun F S => ForAllDataIdealCondition F S ∧ SubringSubmoduleSubmoduleCondition F S ∧ SubringConditionCondition F S) submoduleZModIdentity
def MvPolynomialAnalyticOnNhdCondition : Prop := MvPolynomialSubringCondition_3 fun n D μ₀ g r B _ e => ∀ R M Λ, AevalIffMatrixCondition e R → MixedSiegelBounds.subringInProof 9 g M → M ≤ R → e.SubgroupSubMembershipCondition M Λ → ∀ μ₁ ∈ hermitianDomain D μ₀, ∃ k ≤ F R,
  ∃ (χ : OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M) → MatrixMvPolynomialCondition n ℚ) (f : _ → MixedShimura.FrameMatrix D μ₀ → ℂ), (∀ i, matrixInProof_38 (F R) (χ i) ∧ IsForm D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, IsFrame D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M) (e.σ μ) i
def SubringSubCondition : Prop := MvPolynomialSubringCondition_3 fun _ _ _ g _ _ _ e => ∀ R N M Λ, AevalIffMatrixCondition e R → MixedSiegelBounds.subringInProof 9 g M → N * (F R).factorial ∣ M → e.SubgroupSubMembershipCondition M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def SubmoduleSpanCondition_15 : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ _ _ _ _ e => ∀ R (U : CoeffConstantZeroCondition _), AevalIffMatrixCondition e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | matrixInProof_38 R x} → (existsSurjectiveMapRingHom D μ₀ U).Nonempty → SubmoduleFinAttributeCandData.TotalDegreeCondition (e.lieSubalgebraLieSpan U) (F R)
def SubmoduleCompletionContainsSpecial_2 : Prop := DifferentiableCondition_2 → IdealMvPolynomialCondition_18 → SubringBaseCondition_2 → SubmoduleSymCondition_2 → ∀ F S, submoduleCompletion F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) → PureShimuraBounds.ExplicitInequalitiesImpl F S →
  SubmoduleCardCondition_8 F → FactorialCardCarrierCondition F → SubringConstantFamilyCondition F S → submoduleZModIdentity F S → MvPolynomialAnalyticOnNhdCondition F S → SubringSubCondition F → SubmoduleSpanCondition_15 F → Heights
end MixedShimuraBounds.Q
