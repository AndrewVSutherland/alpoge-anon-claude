import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm2
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)

def ValuationFrameCondition {X ι : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.MvPolynomialEvalCondition_7 β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ LogCondition_2 (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def MvPolynomialTotalDegreeCondition_23 : Prop := ∀ (g n : ℕ) (M M' : ℂ → CellData ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).evalIdentity_2 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).cardLeDistBound = (M' 0).cardLeDistBound ∧ (M' s).IsAdmissibleImpl) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).IsFormImpl (M 0).cardLeDistBound ∧ ∃ Φ, (M s).subsemiringDep (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M 0).toMvPolynomialPolynomialConstBallData) ^ j * (M s).val i j‖ ≤ B

def IsAdmissibleIsIntegrallyClosed : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → CellData ℂ g n), 0 < g → IdealMvPolynomialCutMoveData M N e M' →
  (∀ s, (M s).IsFormImpl (M 0).cardLeDistBound ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : CardCarrier n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).evalIdentity_2 p‖ * ‖s‖ ^ (p.expBound.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, PosDefOrderCondition (M s).toMvPolynomialPolynomialConstBallData H →
      c * ‖s‖ ^ (2 * ((∑ a, aIdentity (M 0).toMvPolynomialPolynomialConstBallData a : ℕ) * (e / N) - v)) ≤ H.det.re

def TopologicalSpaceCondition_4 : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X 1)
  (M : X → CellData ℂ g n) (ψ : X → ℝ), 0 < g → U.MvPolynomialEvalCondition → (∀ p, U.MvPolynomialEvalCondition_3 fun x => (M x).evalIdentity_2 p) →
  (∀ x, (M x).IsFormImpl S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e M', IdealMvPolynomialCutMoveData (M ∘ σ) N e M' ∧ LogCondition_2 σ ψ (-e / N)) →
    ValuationFrameCondition U ψ (fun p x => (M x).evalIdentity_2 p) (fun p => p.expBound.toNat) (∑ i ∈ S₀, i)

def ContainsSpecialLinearImpl : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.IsConnectedCondition → U.ContinuousOnClosedBallCondition ψ → (∀ p, U.MvPolynomialEvalCondition_3 (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : SpaceMvPolynomialIsCoveringMapOnData X 1, C.MvPolynomialEvalCondition → (∀ f, U.MvPolynomialEvalCondition_3 f → C.MvPolynomialEvalCondition_3 f) →
    (∀ σ, C.PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition σ) → ValuationFrameCondition C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.EffectiveFormImpl ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def IdealIsHomogeneousCondition : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.IsConnectedCondition → (∀ p, U.MvPolynomialEvalCondition_3 (c p)) → ValuationFrameCondition U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure DegreeMvPolynomialCondition : Prop where
  blocks : FormsL2Norm.DegreeMvPolynomialCondition
  birationalInProof_3 : FormsL2Norm.SpaceContinuousOnCondition
  birationalInProof_5 : FormsL2Norm.DepLamAllDepData
  tensorInProof_3 : FormsL2Norm.DetCondition_8
  tensorInProof : FormsL2Norm.NumberFieldOrderReductionCondition_2
  tensorInProof_2 : FormsL2Norm.TopologicalSpaceMatrixCondition
  positive : FormsL2Norm.MvPolynomialIsHomogeneousCondition_10
  algebraMapIdentity_61 : FormsL2Norm.TopologicalSpaceIsAdmissible
  constantInProof : IsAdmissibleNotInPrimeCondition
  points : MetricDistPData

def ArithmeticGeneratorsCondition_27 : Prop := DegreeMvPolynomialCondition → MvPolynomialTotalDegreeCondition_23

def DetConditionCondition : Prop := DegreeMvPolynomialCondition → MvPolynomialTotalDegreeCondition_23 → IsAdmissibleIsIntegrallyClosed

def ModelConditionCondition_21 : Prop := ModelCondition → DegreeMvPolynomialCondition → IsAdmissibleIsIntegrallyClosed → TopologicalSpaceCondition_4

def ContainsSpecialLinearCondition_6 : Prop := ModelCondition → DegreeMvPolynomialCondition → ContainsSpecialLinearImpl

def ModelConditionCondition_90 : Prop := ModelCondition → IdealIsHomogeneousCondition

def ContainsSpecialLinearCondition_16 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceCondition_4 → ContainsSpecialLinearImpl → IdealIsHomogeneousCondition → TopologicalSpaceEvalIdentity

structure BirationalData : Prop where
  factorialInProof_13 : ArithmeticGeneratorsCondition_27
  factorialInProof_73 : DetConditionCondition
  integralIdentityCoeffIdentity : ModelConditionCondition_21
  factorialBound : ContainsSpecialLinearCondition_6
  constant : ModelConditionCondition_90
  filterTop_2 : ContainsSpecialLinearCondition_16

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (e : DegreeMvPolynomialCondition) :
    TopologicalSpaceEvalIdentity := by
  have factorialInProof_13 := s.factorialInProof_13 e
  have factorialInProof_73 := s.factorialInProof_73 e factorialInProof_13
  have integralIdentityCoeffIdentity := s.integralIdentityCoeffIdentity l e factorialInProof_73
  have factorialBound := s.factorialBound l e
  have constant := s.constant l
  have filterTop_2 := s.filterTop_2 l e integralIdentityCoeffIdentity factorialBound constant
  exact filterTop_2

end Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
