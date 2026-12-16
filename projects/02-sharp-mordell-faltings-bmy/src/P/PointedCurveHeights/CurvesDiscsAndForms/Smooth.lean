import P.PointedCurveHeights.CurvesDiscsAndForms.NotInPrime
import P.MilnorWoodMethod.NormalCrossingCharts.TowerConstants

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl

variable {X : Type} {n g : ℕ}

def MvPolynomialPolynomialConstBallData.SmoothImpl {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def IdealMvPolynomialCutMoveData (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → MvPolynomialPolynomialConstBallData ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).cardLeDistBound = (C' 0).cardLeDistBound ∧ (C' s).IsAdmissibleImpl) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).subsemiringDep (C' s) (s ^ e) (Φ s)

def NotInPrimeIsIntegrallyClosed [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.PowerSeriesCoeffCondition σ →
  (∃ N e C', IdealMvPolynomialCutMoveData (C ∘ σ) N e C' ∧ ¬ (C' 0).notInPrime ∧ LogCondition_2 σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → LogCondition_2 σ θ 0)) ∧
  (LogCondition_2 σ θ 0 → ∃ N C', IdealMvPolynomialCutMoveData (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def IsDomainCharZeroCondition_2 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : MvPolynomialPolynomialConstBallData R g),
  0 < g → C.IsAdmissibleImpl → C.SmoothImpl → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    NotInPrimeIsIntegrallyClosed U (fun x => C.map (ρ x)) ψ θ → ∃ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U ψ ∧ A.LogConditionCondition_2 U θ

end Arithmetic.MilnorWood.GenusImpl
