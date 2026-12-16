import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
open PureShimuraBounds (ContainsSpecialLinearImpl submoduleCompletion SubmoduleCompletionPairIdentityData casesZero mvPowerSeries_3 subringInProof)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition)
def NumberFieldLamCondition_3 : Prop := ∀ (K k : snocLast) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = OptimalSubvarieties.ThetaGaloisOrbits.numberFieldHeight K ξ \ {ξ} →
  (∀ finiteIndexInProof ∈ T, ∀ (k' : snocLast) [NumberField k'], k ≤ k' → (∀ i, finiteIndexInProof i ∈ k') → submoduleInProof_3 k' (NotInPrimeSubalgebraCondition ξ finiteIndexInProof) (lam finiteIndexInProof)) →
    logDiscr_2 k ≤ logDiscr_2 K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ finiteIndexInProof ∈ T, lam finiteIndexInProof
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubringNumberFieldCondition_5 : Prop := ∀ D M R, mvPowerSeries_3 D R → subringInProof M R → ∀ y ∈ D.X, ∀ (k : snocLast) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = rtImpl ((S.C D).θ M y) i) →
  (∃ ξ, SubalgebraNumberFieldCondition_2 (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ M y)) (rtImpl ((S.C D).θ M y')) O → NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y')) O ∧
      (¬ H.notInPrime (S.C D) y O → y' ∈ PureShimura.fixedFieldMemIcc (D.subMembership 3) {y} → y' ∈ PureShimura.fixedFieldMemIcc (D.subMembership M) {y})
def SubmoduleCompletionCondition : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ c, PureShimuraBounds.Z.ArithmeticAbelianHeightsDualData (S.C D) c F (F R)
def ExplicitInequalitiesCondition_6 : Prop := ∀ F S, SubmoduleCompletionPairIdentityData F → PureShimuraBounds.ExplicitInequalitiesImpl F S → SubmoduleCompletionCondition F S → SubringNumberFieldCondition_5 (casesZero F) S
def YUConditionMatrixConditionCondition : Prop := NumberFieldLamCondition_3 → ∀ F S, SubmoduleCompletionPairIdentityData F → PureShimuraBounds.ExplicitInequalitiesImpl F S → SubmoduleCompletionCondition F S → SubmoduleCompletionExplicitCondition (PureShimuraBounds.mvPolynomialPolynomial (casesZero (casesZero F))) S
def CasesZeroCondition_4 : Prop := NumberFieldLamCondition_3 → SubIffHscalarCondition
def CasesZeroCondition_3 : Prop := NumberFieldLamCondition_3 → ∀ F S, MvPolynomialCarrier_2 F S → PureShimuraBounds.SiegelSetBounds.IntermediateFieldCountableCondition F → SubringSubCondition_5 F S → SubmoduleCompletionExplicitCondition F S → NumberFieldSubalgebraCondition_8 (PureShimuraBounds.mvPolynomialPolynomial (casesZero F)) S
def HImageDisjointCondition_2 : Prop := NumberFieldLamCondition_3 → RelationTransGenCondition (fun F S => SubsemiringDepSubmoduleCondition F S ∧ SubringFilterCondition F S ∧ SubringNumberFieldCondition_5 F S ∧ SubringConditionUnivCondition F S ∧ SubringSubCondition_5 F S ∧ SubmoduleCompletionExplicitCondition F S ∧ NumberFieldSubalgebraCondition_8 F S) fun F S => SubringConditionMvPolynomial F S ∧ ContainsSpecialLinearCondition_3 F S
def HImageDisjointCondition_5 : Prop := SubringBaseCondition_2 → MatrixSubmoduleCondition_12 → hImageDisjoint → ∀ F S, MvPolynomialCarrier_2 F S → BinaryPolynomialIsAlgClosedCondition_2 F S → SubringConditionCondition F S → SubringContainsSpecialLinear_8 (PureShimuraBounds.mvPolynomialPolynomial (casesZero F)) S
def LamCondition_15 : Prop := RelationTransGenCondition (fun F S => PureShimuraBounds.AlgebraicNumbersIsAlgebraicCondition F ∧ BinaryPolynomialIsAlgClosedCondition_2 F S) SubringConstantFamilyCondition
end MixedShimuraBounds
