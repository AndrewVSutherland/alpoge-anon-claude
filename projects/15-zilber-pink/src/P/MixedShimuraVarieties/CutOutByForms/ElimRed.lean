import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Vright

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MvPolynomial
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion SubmoduleCompletionPairIdentityData casesZero mvPolynomialPolynomial IsAlgebraicSubringCondition)
open MixedSiegelBounds (NumberFieldFinrankCondition_4)
open SiegelModularVarieties (IdealIndRenameBindData)

def PrImpl {S S' : FinModelModelPData} (R : S.ValuationSubmonoidCondition S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → IdealIndRenameBindData (S.θ p) u → IdealIndRenameBindData (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_10 f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ IdealIndRenameBindData (S.θ T) x ∧ IdealIndRenameBindData (S'.θ T') x'
def ContainsSpecialLinearCardCondition_27 : Prop := ∀ b, ContainsSpecialLinearImpl b → ∃ ρ : ℂ, NumberFieldFinrankCondition_4 (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, IsAlgebraicSubringCondition b x → σ x = x) ∧
  ∀ (S S' : FinModelModelPData) (R : S.ValuationSubmonoidCondition S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → recInl R b → PrImpl R ρ (A 20 b)
def ExplicitInequalitiesRedCondition : Prop := PureShimuraBounds.K.ContainsSpecialLinearCardCondition → PureShimuraBounds.K.ContainsSpecialLinearNcardCondition → ContainsSpecialLinearCardCondition_27
structure MvPolynomialCarrier_2 (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : Prop where
  grImpl : SubmoduleCompletionPairIdentityData F
  notBallCountable : ∀ D, PureShimuraBounds.SubfieldExplicitInequalities (S.C D)
  nm : PureShimuraBounds.ExplicitInequalitiesImpl F S
  red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F
  ofRealIdentity : PureShimuraBounds.SubMembershipCondition_2 F
  evalMemMul : PureShimura.ContainsSpecialLinearCondition S
  ambientImpl_2 : SubringMvPolynomialCondition_6 F
def RelationTransGenCondition (X Y : (ℕ → ℕ) → EvenAevalIdentityValuationData → Prop) : Prop := ∀ F S, MvPolynomialCarrier_2 F S → X F S → Y (casesZero F) S
def IntCardCondition : Prop := RelationTransGenCondition BinaryPolynomialTopCondition_2 SubringConditionUnivCondition
def intCard_2 : Prop := RelationTransGenCondition BinaryPolynomialTopCondition_2 BinaryPolynomialIsAlgClosedCondition_2
def CasesZeroCondition_6 : Prop := RelationTransGenCondition (fun F S => BinaryPolynomialTopCondition_2 F S ∧ BinaryPolynomialIsAlgClosedCondition_2 F S) SubringSubmoduleSubmoduleCondition
def CasesZeroCondition : Prop := RelationTransGenCondition SubringSubmoduleSubmoduleCondition fun F S => SubsemiringDepSubmoduleCondition F S ∧ ForAllDataIdealCondition F S
def SubgroupZModModelCondition_7 : Prop := ∀ F S, MvPolynomialCarrier_2 F S → SubringSubCondition_5 F S → SubmoduleCompletionExplicitCondition F S → NumberFieldSubalgebraCondition_8 (mvPolynomialPolynomial (casesZero F)) S
def SubmoduleConditionCondition_50 : Prop := RelationTransGenCondition (fun F S => SubsemiringDepSubmoduleCondition F S ∧ SubringConditionUnivCondition F S ∧ SubringSubCondition_5 F S ∧ SubmoduleCompletionExplicitCondition F S ∧ NumberFieldSubalgebraCondition_8 F S) fun F S => SubringConditionMvPolynomial F S ∧ ContainsSpecialLinearCondition_3 F S
def SubmoduleConditionCondition_55 : Prop := RelationTransGenCondition (fun F S => SubringSubmoduleSubmoduleCondition F S ∧ SubsemiringDepSubmoduleCondition F S ∧ ForAllDataIdealCondition F S ∧ SubringConditionMvPolynomial F S) SubringAevalIdentityCondition_2
def SubmoduleConditionCondition_54 : Prop := SubmoduleCondition_6 → SubringConditionAevalIdentity → MixedSiegelBounds.ModelSpecCondition_3 → ∀ F S, MvPolynomialCarrier_2 F S → ForAllDataIdealCondition F S → SubringConditionUnivCondition F S → BinaryPolynomialIsAlgClosedCondition_2 F S → ContainsSpecialLinearCondition_3 F S → SubringAevalIdentityCondition_2 F S → SubringConditionCondition (mvPolynomialPolynomial (mvPolynomialPolynomial (casesZero F))) S
end MixedShimuraBounds
