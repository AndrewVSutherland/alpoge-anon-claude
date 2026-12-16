import P.MilnorWoodMethod.NormalCrossingCharts.RootMultiplicityBall

noncomputable section

namespace Arithmetic.MilnorWood

def SpaceMvPolynomialIsCoveringMapOnData.LogConditionCondition_14 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → ComputableIrreducibleCondition k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.PowerSeriesCoeffCondition σ →
  (∃ N e u, ComputableIrreducibleCondition.IdealMvPolynomialCutMoveData (y ∘ σ) N e u ∧ ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u ∧ LogCondition_2 σ ψ (e / N) ∧
    (e = 0 → (u 0).SubMatrixLowRelEqCases → LogCondition_2 σ θ 0)) ∧
  (LogCondition_2 σ θ 0 → ∃ N u, ComputableIrreducibleCondition.IdealMvPolynomialCutMoveData (y ∘ σ) N 0 u ∧ ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u ∧ (u 0).SubMatrixLowRelEqCases)

def TopologicalSpaceIsPreconnected_3 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (y : X → ComputableIrreducibleCondition k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).ValuationCondition) →
    U.LogConditionCondition_14 y ψ θ → ∃ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U ψ ∧ A.LogConditionCondition_2 U θ

end Arithmetic.MilnorWood
