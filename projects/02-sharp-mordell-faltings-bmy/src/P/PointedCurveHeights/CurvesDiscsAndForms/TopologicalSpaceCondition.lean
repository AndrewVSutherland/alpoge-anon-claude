import P.PointedCurveHeights.CurvesDiscsAndForms.Smooth

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl

variable {X : Type} {n g : ℕ}

def expInProof_48 (C : X → MvPolynomialPolynomialConstBallData ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (sNeMass (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure TopologicalSpacePosFibreData [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).IsAdmissibleImpl ∧ (C x).ValuationSubringMvPolynomial ∧ (C x).SubMatrixLowRelEqCases ∧ (C x).cardLeDistBound = G ∧ IsIntegrallyClosed (C x).ring
  detIdentityZeroLeOne : ∀ j w, U.MvPolynomialEvalCondition_3 fun x => (C x).c j w
  powDvdIdeal : U.ContinuousOnClosedBallCondition ψ
  model : ∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e C', IdealMvPolynomialCutMoveData (C ∘ σ) N e C' ∧ LogCondition_2 σ ψ (-e / N)

def ArithmeticGenusCondition_6 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def TopologicalSpaceEffectiveForm : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (C : X → MvPolynomialPolynomialConstBallData ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.IsConnectedCondition → TopologicalSpacePosFibreData U C G ψ → ArithmeticGenusCondition_6 U C P W →
    ∀ ε > (0 : ℝ), U.EffectiveFormImpl (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - expInProof_48 C P W + ε • U.α)

def TopologicalSpaceCondition_5 : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X 1) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.IsConnectedCondition → TopologicalSpacePosFibreData U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end Arithmetic.MilnorWood.GenusImpl
