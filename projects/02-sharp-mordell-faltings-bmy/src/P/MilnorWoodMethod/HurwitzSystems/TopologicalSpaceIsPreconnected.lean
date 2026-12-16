import P.MilnorWoodMethod.NormalCrossingCharts.RootMultiplicityBall

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.MarkedCurves

abbrev TopologicalSpaceCarrier (k d n : ℕ) : Type := ComputableIrreducibleCondition k d × (Fin n → ℂ × ℂ)

namespace TopologicalSpaceCarrier
variable {k d n : ℕ} (u : TopologicalSpaceCarrier k d n)

def evalIff (κ : ℂ) (u : TopologicalSpaceCarrier k d n) : TopologicalSpaceCarrier k d n :=
  (ComputableIrreducibleCondition.evalIff κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def SubMatrixLowRelEqCases : Prop := u.1.SubMatrixLowRelEqCases ∧ Function.Injective u.2

def ValuationCondition : Prop := u.1.ValuationCondition ∧ (∀ i, u.2 i ∈ u.1.aevalEqAlgebraMap univ) ∧ Function.Injective fun i => (u.2 i).1

def CharZeroIntermediateFieldCondition : Prop := u.1.SubMatrixLowRelEqCases → ∀ i, (u.1.F (u.2 i).1).Separable

def TopologicalSpaceCondition (u : ℂ → TopologicalSpaceCarrier k d n) : Prop := ComputableIrreducibleCondition.TopologicalSpaceCondition (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.InlLeadCondition ((u 0).2 i).1

def IdealMvPolynomialCutMoveData (y : ℂ → TopologicalSpaceCarrier k d n) (N : ℕ) (e : ℤ) (u : ℂ → TopologicalSpaceCarrier k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).CharZeroIntermediateFieldCondition ∧ ¬TopologicalSpaceCondition u ∧ ∃ H : ℂ × ℂ → TopologicalSpaceCarrier k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).SubMatrixLowRelEqCases) ∧ {l | ¬(H (s, l)).ValuationCondition}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = evalIff (s ^ e) (u s) ∧ (u s).ValuationCondition

end TopologicalSpaceCarrier

def LogConditionCondition_15 {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (y : X → TopologicalSpaceCarrier k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.PowerSeriesCoeffCondition σ →
  (∃ N e u, TopologicalSpaceCarrier.IdealMvPolynomialCutMoveData (y ∘ σ) N e u ∧ LogCondition_2 σ ψ (e / N) ∧ (e = 0 → (u 0).SubMatrixLowRelEqCases → LogCondition_2 σ θ 0)) ∧
  (LogCondition_2 σ θ 0 → ∃ N u, TopologicalSpaceCarrier.IdealMvPolynomialCutMoveData (y ∘ σ) N 0 u ∧ (u 0).SubMatrixLowRelEqCases)

def TopologicalSpaceIsPreconnected : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X m)
  (y : X → TopologicalSpaceCarrier k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).ValuationCondition) → LogConditionCondition_15 U y ψ θ → ∃ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U ψ ∧ A.LogConditionCondition_2 U θ

end Arithmetic.MilnorWood.MarkedCurves
