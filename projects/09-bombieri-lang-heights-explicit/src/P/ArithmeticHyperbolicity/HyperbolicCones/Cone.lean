import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

def evalLeUniv (G : MvPolynomial (Fin N) ℂ) (y : Space N) : Space N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  naturalInProof_8 : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + naturalInProof_8 = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : Space N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin naturalInProof_8 → Fin count,
    LinearIndependent ℂ (fun a => evalLeUniv (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def cardEqT {k : ℕ} (B : Fin k → Space N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def measurableEqCons (y V : Space N) : ℝ := (detIdentity y * detIdentity V - ‖star y ⬝ᵥ V‖ ^ 2) / detIdentity y ^ 2

def distBound_4 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : Space k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def ContDiffOnCondition (φ : Space N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def ballDetIdentity (X : ℂ → Space N) : ℝ := ∫ z in ball (0 : ℂ) 1, detIdentity (deriv X z) / detIdentity (X z)

def logDetIdentity (δ : ℝ) (φ : Space N → ℝ) (y : Space N) (B : Fin (n + 1) → Space N) : ℝ :=
  (1 + δ) * Real.log (cardEqT B) - (n + 1 - δ) * Real.log (detIdentity y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def ContinuousOnClosedBallCondition (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def AnalyticOnNhdClosedBallCondition (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def pts : Set (Space N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def EqnCondition (y V : Space N) : Prop := ∀ j, evalLeUniv (C.eqn j) y ⬝ᵥ V = 0

def OrthonormalCondition (y : Space N) (B : Fin (n + 1) → Space N) : Prop :=
  y ∈ C.pts ∧ (∀ a, C.EqnCondition y (B a)) ∧ LinearIndependent ℂ B

def ContinuousOnPtsCondition (K : Space N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.pts ∧
  (∀ y ∈ C.pts, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → Space N) (B : ℂ → Fin (n + 1) → Space N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.OrthonormalCondition (X t) (B t)) →
      fderivInProof (fun t => Real.log (cardEqT (B t))) z 1 = distBound_4 (Matrix.of (K (X z))) (deriv X z)

def DifferentiableOnBallCondition (X : ℂ → Space N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.pts

def DerivCondition (x : Space N) (D : ℝ) : Prop := ∀ X, C.DifferentiableOnBallCondition X → X 0 = x → measurableEqCons x (deriv X 0) ≤ D

def SpaceAnalyticOnNhdCondition (δ : ℝ) (x : Space N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space N) (B : ℂ → Fin (n + 1) → Space N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (B z)) →
    logDetIdentity δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => logDetIdentity δ 0 (X z) (B z)) 0 1

def KaehlerDifferentialCondition_2 (X : ℂ → Space N) (B : ℂ → Fin n → Space N) (L : ℂ → Fin (n + 1) → Space N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space N) b = if a = b then 1 else 0

def EqnCondition_2 (T : ℝ) (X : ℂ → Space N) (B : ℂ → Fin n → Space N) (L : ℂ → Fin (n + 1) → Space N) : Prop :=
  C.KaehlerDifferentialCondition_2 X B L ∧ AnalyticOnNhdClosedBallCondition T X ∧ AnalyticOnNhdClosedBallCondition T B ∧ AnalyticOnNhdClosedBallCondition T L

def AddSubmonoidIsOpenIsOpenAnalyticOn (ρ T : ℝ) (X V : ℂ → Space N) (Y : ℂ → ℂ → Space N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.pts) ∧
  ∃ (W : ℂ → Space N) (R : ℂ → ℂ → Space N), AnalyticOnNhdClosedBallCondition T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, AnalyticOnNhdClosedBallCondition T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure ConeSpaceToConeEqnData (N n : ℕ) extends Cone N n where
  algebraicIndependentIdentity : Space N → Fin N → Fin N → ℂ
  fieldIdentityInl : toCone.ContinuousOnPtsCondition algebraicIndependentIdentity

namespace ConeSpaceToConeEqnData
variable (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ)

def natDegreeIdentity (y V : Space N) : ℝ :=
  (1 + δ) * distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V - (n + 1 - δ) * measurableEqCons y V + fderivInProof φ y V

def SpaceConsCondition (y : Space N) : Prop := ∃ V : Fin n → Space N, C.OrthonormalCondition y (Fin.cons y V) ∧
  ∑ j, C.natDegreeIdentity δ φ y (V j) < n ∧ Real.exp (-φ y) * detIdentity y ^ (n + 1) < cardEqT (Fin.cons y V : Fin (n + 1) → Space N)

def PtsCondition_2 : Prop := ContDiffOnCondition φ ∧ ∀ y ∈ C.pts, C.SpaceConsCondition δ φ y

def sInfPtsCondition (y : Space N) : ℝ := sInf {a | ∃ ψ, C.PtsCondition_2 δ ψ ∧ ψ y = a}

def ballLog (X : ℂ → Space N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.natDegreeIdentity δ φ (X z) (deriv X z)

def mvPolynomialInProof_4 (ε : ℝ) (X : ℂ → Space N) : ℝ := measurableEqCons (X 0) (deriv X 0) - C.ballLog δ φ X - ε * ballDetIdentity X

def NatAbsMinCondition (x : Space N) (X : ℂ → Space N) : Prop := C.DifferentiableOnBallCondition X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball 0 1)

def MvPolynomialCondition_5 (ε : ℝ) (x : Space N) (X : ℂ → Space N) : Prop :=
  C.NatAbsMinCondition x X ∧ ∀ Y, C.NatAbsMinCondition x Y → C.mvPolynomialInProof_4 δ φ ε Y ≤ C.mvPolynomialInProof_4 δ φ ε X

def IsHomogeneousPtsCondition {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.pts, detIdentity y = 1 →
    (∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.EqnCondition y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → Space N, C.OrthonormalCondition y (Fin.cons y b) →
      (∀ ξ : Space N, ξ ⬝ᵥ y = 0 → detIdentity (fun j => ξ ⬝ᵥ b j) =
        distBound_4 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.natDegreeIdentity δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ cardEqT (Fin.cons y b : Fin (n + 1) → Space N)

end ConeSpaceToConeEqnData

end Arithmetic.Hyperbolic
