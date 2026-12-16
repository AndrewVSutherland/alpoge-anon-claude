import P.MilnorWoodMethod.NormalCrossingCharts.TowerConstants

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood

abbrev CardZModCondition (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev ComputableIrreducibleCondition (k d : ℕ) : Type := (CardZModCondition k → ℂ) × (Fin d → ℂ)

def orderEqLeadingCoeff {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace ComputableIrreducibleCondition
variable {k d : ℕ} (u : ComputableIrreducibleCondition k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : CardZModCondition k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def evalIff (κ : ℂ) (u : ComputableIrreducibleCondition k d) : ComputableIrreducibleCondition k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def aevalEqAlgebraMap (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def CardConnectedComponentsCondition (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.aevalEqAlgebraMap (ball β r \ {β}))) = n

def InlLeadCondition (β : ℂ) : Prop := ∃ n, u.CardConnectedComponentsCondition β n ∧ (orderEqLeadingCoeff u.2).rootMultiplicity β + n = k

def SubMatrixLowRelEqCases : Prop := ∀ β, u.InlLeadCondition β

def ValuationCondition : Prop := u.SubMatrixLowRelEqCases ∧ (orderEqLeadingCoeff u.2).Separable

def OrthonormalCondition (u : ℂ → ComputableIrreducibleCondition k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).aevalEqAlgebraMap univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).aevalEqAlgebraMap (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (orderEqLeadingCoeff (u s).2).eval T * χ (s, T) ^ 2

def TopologicalSpaceCondition (u : ℂ → ComputableIrreducibleCondition k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).InlLeadCondition β') ∧ (u 0).CardConnectedComponentsCondition β n ∧
  (orderEqLeadingCoeff (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, OrthonormalCondition u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).aevalEqAlgebraMap (ball β r \ {β}), ∀ z' ∈ (u 0).aevalEqAlgebraMap (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).aevalEqAlgebraMap (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def IdealMvPolynomialCutMoveData (y : ℂ → ComputableIrreducibleCondition k d) (N : ℕ) (e : ℤ) (u : ℂ → ComputableIrreducibleCondition k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → ComputableIrreducibleCondition k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).SubMatrixLowRelEqCases) ∧
    {l | ¬(H (s, l)).ValuationCondition}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = evalIff (s ^ e) (u s) ∧ (u s).ValuationCondition

end ComputableIrreducibleCondition

def SpaceMvPolynomialIsCoveringMapOnData.NotInPrimeIsIntegrallyClosed {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → ComputableIrreducibleCondition k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e u, ComputableIrreducibleCondition.IdealMvPolynomialCutMoveData (y ∘ σ) N e u ∧ ¬ComputableIrreducibleCondition.TopologicalSpaceCondition u ∧ LogCondition_2 σ ψ (e / N) ∧
      (LogCondition_2 σ θ 0 ↔ e = 0 ∧ (u 0).SubMatrixLowRelEqCases)

def TopologicalSpaceContinuousOn : Prop := ∀ (k d : ℕ) (u : ComputableIrreducibleCondition k d) (X : Type) [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.MvPolynomialEvalCondition → C.MvPolynomialEvalCondition_7 β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.detLogIff fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.CardConnectedComponentsCondition b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def TopologicalSpaceIsPreconnected_2 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → ComputableIrreducibleCondition k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).ValuationCondition) → U.NotInPrimeIsIntegrallyClosed y ψ θ →
    ∃ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U ψ ∧ A.LogConditionCondition_2 U θ

end Arithmetic.MilnorWood
