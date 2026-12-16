import P.TranscendenceValuations.PrimeReductionFilters.SubringContainsSpecialLinear
import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace PointwiseStopTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter UniformBounds Classical Pointwise
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
def InrCardCondition : Prop := CharPPerfectFieldCondition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, SubmoduleMemInsertOverData Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → TotalDegreeCondition_2 p y C (submoduleAddSubmonoid Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (submoduleAddSubmonoid Ω (D <| .inr ·) x θ a 1)
def ValuationConditionSubCondition : Prop := CharPPerfectFieldCondition fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, TotalDegreeCondition_2 p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', GenLinMonPerfectFieldData p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def FullConditionSubmoduleCondition : Prop := FullCondition_2 → UpdateFielCondition → SpanCardCondition → SpanCardCondition_2 → InrCardCondition → ValuationConditionSubCondition → SubmoduleCondition_75
def SubmoduleFinrankCondition_3 : Prop := CharPPerfectFieldCondition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → MvPolynomialReflMoveIntegerCases (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, ValuationSubringFintyCondition p y C (W ^ (J - i) * K i) F
def SubmoduleFilterCondition_4 : Prop := SubalgebraEndCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, submoduleInProof_3 Ω y D s w a b V → ∀ W : Wf AlgebraicClosureCarrier, KillingFormToSubmoduleCondition W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in filterInProof, p % m = 1 → ∃ h ∈ F p, submoduleInProof_2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, submoduleInProof_2 (W R p) g = submoduleInProof_2 _ h * submoduleInProof_2 _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι => ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
    (∀ g ∈ M, SubringAlgebraMapCondition AlgebraicClosureCarrier t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in filterInProof, p % m = 1 → ∀ [subringMvPolynomial_3 (W Ω p) (W L p)] (T : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = submoduleInProof_2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ submoduleInProof_2 (W L p) '' M}
def ToLinearMapCondition : Prop := UpdateFielCondition → IsHomogeneousAdjoinCondition → AdjoinRangeCondition_13 → SubmoduleFinrankCondition_3 → SubmoduleFilterCondition_4
def ToLinearMapCondition_2 : Prop := SubmoduleFilterCondition_4 → SubmoduleLinearIndependentCondition_2
end PointwiseStopTheory
