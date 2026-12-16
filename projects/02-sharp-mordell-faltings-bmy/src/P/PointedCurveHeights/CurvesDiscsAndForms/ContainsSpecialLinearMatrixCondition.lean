import P.PointedCurveHeights.CurvesDiscsAndForms.AckCondition
import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds
open Hyperbolic (Space)

def TopologicalSpaceSpaceCondition_2 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.IsConnectedCondition → U.ContinuousInjectiveCondition y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.EffectiveFormImpl Λ → ∃ g ∈ U.countableLeIntermediateField (Λ + (n + 1 : ℝ) • maxLeRange y), g ≠ 0

def TopologicalSpaceSpaceCondition_17 : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.IsConnectedCondition → U.ContinuousInjectiveCondition y → U.Indep (fun i x => y x (b i)) 1 →
  U.IsHomogeneousEvalCondition y κ → (∀ ε > (0 : ℝ), U.EffectiveFormImpl (κ - maxLeRange y + ε • U.α)) → U.EffectiveFormImpl ((e : ℝ) • maxLeRange y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.isBoundedAtImInftyGtModularForm ((j + n + 3 : ℝ) • κ - (j : ℝ) • maxLeRange y), h ≠ 0

def ExpBoundInlIdentityCondition : Prop := SubalgebraInjectiveCondition fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.isBoundedAtImInftyGtModularForm ((m : ℝ) • A.expBound U c - (j : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.integralIdentity_3 b) ^ m

def ContainsSpecialLinearMatrixCondition_6 : Prop := ModelCondition → TopologicalSpaceCharpolyIdentity → TopologicalSpaceCoeffCondition → TopologicalSpaceSpaceCondition_2
def ContainsSpecialLinearMatrixCondition_5 : Prop := ModelCondition → TopologicalSpaceSpaceCondition_2 → TopologicalSpaceSpaceCondition_17
def ContainsSpecialLinearMatrixCondition_10 : Prop := ModelCondition → ContinuousOnCondition_3 → ElimConditionCondition → InlIdentityElimConditionCondition → ExpBoundInlIdentityCondition
def ContainsSpecialLinearMatrixCondition_4 : Prop := EtaleCoordinatesDerivationCondition → NumberFieldEqnConditionCondition → MaxCandidateOrderCondition → ContainsSpecialLinearImpl → MatrixCondition_2 → DerivationModelCondition → PolynomialMvPolynomialNumRelData → ElimConditionCondition →
  InlIdentityElimConditionCondition → ExpBoundInlIdentityCondition → TopologicalSpaceSpaceCondition_17 → CombCondition → PositivityImpl → BasisDerivationCondition

end Arithmetic.MilnorWood.TupleHeightInequality
