module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def UnivFilterCondition : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ),
    f.SubMatrixLowRelEqCases → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.LiftCondition_2 (u i)) →
      (∀ s, FormCondition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightInProof_3 (choice f u s)

def FilterCondition : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogeneousCondition G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), ¬ f.ProjectivizationLiftCondition B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCondition_2 (u i)) ∧ ∀ s, FormCondition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end Arithmetic.PreperiodicPoints
