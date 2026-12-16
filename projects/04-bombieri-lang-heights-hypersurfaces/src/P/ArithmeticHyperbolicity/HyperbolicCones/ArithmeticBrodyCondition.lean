import P.ArithmeticHyperbolicity.HyperbolicCones.EqnRoot
import P.ArithmeticHyperbolicity.HyperbolicCones.Regular

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace Arithmetic.Brody
open Hyperbolic

variable {n : ℕ}

def SpaceContDiffCondition_6 (c : ℝ) (w : Space n → ℝ) (y : Space n) : Prop :=
  ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → MatrixDetCondition_11 c ψ y

def matrixFderiv_5 (f : Space n → Space n) (y : Space n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (tendstoGtAtTop_3 j)).det‖ ^ 2

def sInfExp (ρ : Space n → ℝ) (τ : ℝ) (a w : Space n → ℝ) (y : Space n) : ℝ :=
  sInf ((fun σ => arithmeticHyperbolic ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def valuationEqOne_2 (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def ContDiffOnFderivCondition (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) : Prop := ∀ U t, Z.IsOpenDifferentiableOnCondition U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ fderivInProof (fun ξ => W (ξ, t ξ)) y v

def ProjectiveVarietiesMeasurableSet (Z : UniformlyEncardCondition n) (μ : ℝ) (Q : Set (Space n) → Set (Space n) → (Space n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (Space n)) (t : Fin k → Space n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.IsOpenDifferentiableOnCondition (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def ArithmeticBrodyCondition_2 (Z : UniformlyEncardCondition n) (w : Space n × ℂ → ℝ) (μ : ℝ) : Prop :=
  ProjectiveVarietiesMeasurableSet Z μ fun U _ t c => SpaceContDiffCondition_2 U c fun ξ => w (ξ, t ξ)

def ArithmeticBrodyCondition_8 (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (μ : ℝ) : Prop :=
  ProjectiveVarietiesMeasurableSet Z μ fun _ K t c => ∀ y ∈ K, MatrixDetCondition_11 c (fun ξ => W (ξ, t ξ)) y

def AlgebraMapRedCondition (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (μ : ℝ) : Prop :=
  ProjectiveVarietiesMeasurableSet Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, detIdentity (P *ᵥ v) ≤ fderivInProof (fun ξ => W (ξ, t ξ)) y v

def LinearIndependentAdjoinCondition (Z : UniformlyEncardCondition n) (a : ℕ) (W : Space n × ℂ → ℝ) {k : ℕ} (h : Fin k → Space n × ℂ → ℂ) : Prop :=
  (∀ i, Z.DifferentiableOnCondition (h i) ∧ Z.NNRealCompletionIdentityCondition a (fun p => W p + Real.log (1 + detIdentity p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.pts, ∑ i, c i * h i p = 0) → c = 0

def SpaceRestrictScalarsCondition : Prop := ∀ (n : ℕ) (L : Space n →L[ℂ] Space n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (tendstoGtAtTop_3 j)).det‖ ^ 2

def MvPolynomialVolumeCondition_4 : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : Space n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def SpaceIsPreconnectedCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (U V S : Set (Space n)) (t u : Space n → ℂ), Z.IsOpenDifferentiableOnCondition U t →
  Z.IsOpenDifferentiableOnCondition V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def SpaceIsOpenCondition_13 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (w ρ : Space n → ℝ), IsOpen Ω → ExpCondition Ω w → ContDiffTsupportCondition ρ →
  ∀ (y : Space n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : Space n × ℝ => arithmeticHyperbolic ρ p.2 w p.1) (y, s)

def SpaceIsOpenCondition_12 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (w ρ : Space n → ℝ), IsOpen Ω → ExpConditionClosedBallCondition Ω w → ContDiffTsupportCondition ρ →
  ∀ (y : Space n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ fderivInProof (fun p : Space n × ℂ => arithmeticHyperbolic ρ ‖p.2‖ w p.1) (y, s) v

def SpaceIsOpenCondition_16 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (w ρ : Space n → ℝ) (c : ℝ), IsOpen Ω → ExpConditionClosedBallCondition Ω w → ContDiffTsupportCondition ρ →
  SpaceContDiffCondition_2 Ω c w → ∀ (y : Space n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, fderivInProof (fun p : Space n × ℂ => arithmeticHyperbolic ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def SpaceIsOpenCondition_14 : Prop := ∀ (n : ℕ) (U : Set (Space n)) (a : Space n → ℝ) (G : Space n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    fderivInProof (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      fderivInProof (fun p : Space n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def SpaceIsOpenCondition_15 : Prop := ∀ (n : ℕ) (Ω U : Set (Space n)) (w ρ a : Space n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  ExpConditionClosedBallCondition Ω w → ContDiffTsupportCondition ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, fderivInProof a y v ≤ 0) →
  ContDiffOn ℝ ∞ (sInfExp ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ fderivInProof (sInfExp ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → sInfExp ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, SpaceContDiffCondition_2 Ω c w → MatrixDetCondition_11 (c / 2 ^ n) (sInfExp ρ τ a w) y

def PolynomialMvPolynomialCondition_34 : Prop := ∀ (n N e b : ℕ) (Z : UniformlyEncardCondition n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.metricStrictBound ^ e) → Z.ExpConditionCondition w →
  (∀ p ∈ Z.pts, w p ≤ A + a * Real.log (1 + detIdentity p.1) - b * Real.log (detIdentity (Z.matrixIdentity_3 X e p))) → ArithmeticBrodyCondition_2 Z w μ →
  ∃ (W : Space n × ℂ → ℝ) (A' : ℝ), ContDiffOnFderivCondition Z W ∧ ArithmeticBrodyCondition_8 Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.pts, W p ≤ A' + (a + τ) * Real.log (1 + detIdentity p.1) - b * Real.log (detIdentity (Z.matrixIdentity_3 X e p))

def SpaceContDiffAtCondition_4 : Prop := ∀ (n : ℕ) (f : Space n → ℝ) (y : Space n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  MatrixDetCondition_11 c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, detIdentity (P *ᵥ v) ≤ fderivInProof f z v

def OpensIsAffineOpenCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (μ : ℝ), 0 < n → ContDiffOnFderivCondition Z W → ArithmeticBrodyCondition_8 Z W μ →
  AlgebraMapRedCondition Z W (μ / 4)

def TopologicalSpaceSpaceCondition_7 : Prop := ∀ (n : ℕ) (K : Set (Space n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → Space n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def IocContinuousCondition : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (valuationEqOne_2 ε) ∧ (∀ x ≥ 0, valuationEqOne_2 ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (Space n)) (W : Space n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : Space n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * detIdentity (P *ᵥ v) ≤ fderivInProof W ξ v) →
      ContDiffIsLocalMaxCondition U fun ξ => W ξ + N * valuationEqOne_2 ε (detIdentity (P *ᵥ (ξ - y)))

def DetDetIdentityCondition (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (Space n)) (t : Fin k → Space n → ℂ)
    (y : Fin k → Space n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.IsOpenDifferentiableOnCondition (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | detIdentity (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * detIdentity (P i *ᵥ v) ≤ fderivInProof (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def SpaceMatrixCondition : Prop := ∀ (n k : ℕ) (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (U : Fin k → Set (Space n))
  (t : Fin k → Space n → ℂ) (y : Fin k → Space n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), ContDiffOnFderivCondition Z W →
  DetDetIdentityCondition Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.ExpConditionCondition w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * valuationEqOne_2 ε (detIdentity (P i *ᵥ (ξ - y i)))

def SpaceClosedBallCondition_4 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ a : ℕ, ∀ (U : Set (Space n)) (t : Space n → ℂ) (y₀ : Space n)
  (r : ℝ), Z.IsOpenDifferentiableOnCondition U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space n × ℂ → ℝ) (g : Space n → ℂ),
    Z.ExpConditionCondition w → ContDiffHasCompactSupportCondition (ball y₀ r) g → ∃ h, Z.DifferentiableOnCondition h ∧
      Z.NNRealCompletionIdentityCondition a (fun p => w p + Real.log (1 + detIdentity p.1)) h ∧ ∀ V u, Z.IsOpenDifferentiableOnCondition V u →
        eNNRealLeMetric V (fun ξ => Z.completionIdentity a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + detIdentity ξ)) ≤
          C * eNNRealLeMetric (ball y₀ r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + detIdentity ξ))

def NumberFieldIsGaloisCondition_3 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ a : ℕ, ∀ (k : ℕ) (W : Space n × ℂ → ℝ)
  (U : Fin k → Set (Space n)) (t : Fin k → Space n → ℂ) (y : Fin k → Space n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    ContDiffOnFderivCondition Z W → DetDetIdentityCondition Z W U t y P → ∃ h : Fin k → Space n × ℂ → ℂ, LinearIndependentAdjoinCondition Z a W h

def ValuationSubringDetLogCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (μ : ℝ), ContDiffOnFderivCondition Z W → AlgebraMapRedCondition Z W μ →
  ∀ᶠ m : ℕ in atTop, ContDiffOnFderivCondition Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (Space n))
    (t : Fin k → Space n → ℂ) (y : Fin k → Space n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      DetDetIdentityCondition Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def PolynomialMvPolynomialCondition_33 : Prop := ∀ (n N e b : ℕ) (Z : UniformlyEncardCondition n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.metricStrictBound ^ e) → Z.ExpConditionCondition w →
  (∀ p ∈ Z.pts, w p ≤ A + a * Real.log (1 + detIdentity p.1) - b * Real.log (detIdentity (Z.matrixIdentity_3 X e p))) → ArithmeticBrodyCondition_2 Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.pts, ‖derivationInProof_2 (S i) p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) ≤ B * (1 + detIdentity p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def SpaceIsOpenCondition_11 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (w : Space n × ℂ → ℝ) (η : Space n × ℂ → Space n) (Q : Set (Space n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.pts → (∀ j, Z.DifferentiableOnCondition fun p => η p j) →
  (∀ U t, Z.IsOpenDifferentiableOnCondition U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    SpaceContDiffCondition_6 (κ * matrixFderiv_5 (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → ArithmeticBrodyCondition_2 Z w (κ * (volume Q).toReal / 4)

def ArithmeticBrodyCondition_9 : Prop := PolynomialMvPolynomialCondition → SpaceIsPreconnectedCondition
def ArithmeticBrodyCondition_13 : Prop := SpaceContDiffAtCondition → ClosedBallContDiffAtCondition → SpaceIsOpenCondition_13 → SpaceIsOpenCondition_12
def ArithmeticBrodyCondition_7 : Prop := SpaceContDiffAtCondition → SpaceIsOpenCondition_4 → EuclideanSpaceUpperSemicontinuous → SpaceIsOpenCondition_13 → SpaceIsOpenCondition_16
def ArithmeticBrodyCondition_6 : Prop := SpaceContDiffAtCondition → SpaceIsOpenCondition_3 → SpaceIsOpenCondition_13 → SpaceIsOpenCondition_12 → SpaceIsOpenCondition_16 → SpaceIsOpenCondition_14 → SpaceIsOpenCondition_15
def ArithmeticBrodyCondition_11 : Prop := SpaceContDiffAtCondition → DepLamAllDepData → SpaceIsOpenCondition_4 → SpaceIsOpenCondition_3 → PolynomialMvPolynomialCondition → SpaceIsPreconnectedCondition → SpaceIsOpenCondition_15 → PolynomialMvPolynomialCondition_34
def ArithmeticBrodyCondition_4 : Prop := SpaceContDiffAtCondition → SpaceContDiffAtCondition_2 → SpaceContDiffAtCondition_4
def ArithmeticSmoothCurveCondition_12 : Prop := SpaceContDiffAtCondition_4 → OpensIsAffineOpenCondition
def ModelConditionCondition_15 : Prop := SpaceRestrictScalarsCondition → MvPolynomialVolumeCondition_4 → TopologicalSpaceSpaceCondition_7
def ArithmeticBrodyCondition : Prop := SpaceContDiffAtCondition → DepLamAllDepData → IocContinuousCondition
def ArithmeticBrodyCondition_10 : Prop := SpaceIsPreconnectedCondition → IocContinuousCondition → SpaceMatrixCondition
def ArithmeticBrodyCondition_14 : Prop := SpaceContDiffAtCondition → SpaceIsOpenCondition → SpaceIsOpenCondition_4 → SpaceDifferentiableOnCondition_2 → PolynomialMvPolynomialCondition → SpaceRootCondition → SpaceClosedBallCondition_4
def CorollariesCondition_48 : Prop := SpaceIsOpenCondition → MvPolynomialVolumeCondition_4 → SpaceMatrixCondition → SpaceClosedBallCondition_4 → NumberFieldIsGaloisCondition_3
def ArithmeticBrodyCondition_3 : Prop := TopologicalSpaceSpaceCondition_7 → ValuationSubringDetLogCondition
def ArithmeticBrodyCondition_12 : Prop := AddSubmonoidIsFormCondition_2 → PtsDetIdentityCondition → PolynomialMvPolynomialCondition_34 → OpensIsAffineOpenCondition → ValuationSubringDetLogCondition → NumberFieldIsGaloisCondition_3 →
  PolynomialMvPolynomialCondition_33
def ArithmeticBrodyCondition_5 : Prop := SpaceIsOpenCondition → PolynomialMvPolynomialCondition → SpaceRestrictScalarsCondition → SpaceIsOpenCondition_11

end Arithmetic.Brody
