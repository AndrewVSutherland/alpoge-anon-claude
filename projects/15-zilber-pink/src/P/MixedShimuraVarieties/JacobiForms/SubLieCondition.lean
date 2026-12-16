import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupPtsCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties.F (isHomogeneousIdentity)
def DifferentiableExpSubmoduleDimData {g r : ℕ} {B : SubmoduleFinAttributeCandData g} (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (a : B.P r) (S : Set (B.P r)) : Prop :=
  ∃ (E₂ : Dt) (e₂ : _) (𝔥 : _) (G : CoeffConstantZeroCondition E₂.n), AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ ∧ S.Nonempty ∧ (∀ T T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership T T') →
    ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership Z Z')) ∧ S = fixedFieldMemIcc M {z | KeepKeepData B B e₂ 𝔥 G a z}
def EqvConditionBallConditionCondition (S : EvenAevalIdentityValuationData) : Prop := SubringModelCondition S fun _ r M 𝔲 B _ _ θ => ∀ a ∈ B.X r,
  SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity θ) (DifferentiableExpSubmoduleDimData M 𝔲 a) ∧ SiegelModularVarieties.F.ClosedConditionCondition_2 (B.X r) (isHomogeneousIdentity θ) (DifferentiableExpSubmoduleDimData M 𝔲 a)
def EqvCondition_3 : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → IsOpenIsConnectedCondition_2 → MeasurableSpaceMeasureCondition → StarRingEndNcardCondition → ModelSubmoduleSubmoduleCondition → InfinitePlaceModelCondition → MatrixOptCondition → InfinitePlaceSubmoduleCondition → ∀ S, IsAlgebraicSpecCondition S → BallCondition S → EqvConditionBallConditionCondition S
def EqvClosedConditionCondition : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ _ _ _ 𝔲 e => ∀ M Γ, e.SubgroupSubMembershipCondition M Γ → ∀ a ∈ hermitianDomain D μ₀, ∀ W ⊆ hermitianDomain D μ₀, OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W →
  (SubmoduleElimCondition_4 D μ₀ Γ a W ↔ DifferentiableExpSubmoduleDimData M 𝔲 (e.σ a) (fixedFieldMemIcc M (e.σ '' W)))
def ClosedConditionFormsCondition_3 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ S, DimCondition D μ₀ Γ → SubmoduleSubmoduleCondition_3 D μ₀ Γ S → SiegelModularVarieties.F.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Γ) S
def EqvCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ, ∀ a ∈ hermitianDomain D μ₀, (∀ S, SubmoduleElimCondition_4 D μ₀ Γ a S → SubmoduleSubmoduleCondition_3 D μ₀ Γ S) ∧
  ∀ p ∈ subringEqOver D μ₀ a, SubmoduleElimCondition_4 D μ₀ Γ a (OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) {p})
def EqvConditionCondition_2 : Prop := MinpolyIdentityFinrankCondition → IsAlgClosedDenCondition → SubfieldCountableCondition → ClosedFormsCondition → AddSubgroupMatrixCondition → AddSubgroupMatrixCondition_3 → InfinitePlaceClosedCondition → EqvClosedConditionCondition → ClosedConditionFormsCondition_3 → EqvCondition → ModelSubmoduleSubmoduleCondition → MatrixOptCondition → (∃ S, EqvConditionBallConditionCondition S) → SubgroupPtsCondition
def SubLieCondition : Prop := (ZilberPink → CardDimCondition) ∧ (EqvCondition → SubgroupPtsCondition → SubgroupPtsCondition_4)
end MixedShimura
