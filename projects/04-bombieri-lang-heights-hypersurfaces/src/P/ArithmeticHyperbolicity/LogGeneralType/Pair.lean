import P.ArithmeticHyperbolicity.HyperbolicCones.Chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

def sumEqRange {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (c : Space R) : Space P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  boundaryFrom : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  comapBound : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.pts,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (boundaryFrom l)) = MvPolynomial.eval y (∑ l', A l' * boundaryFrom l')
  fibre : ∀ y ∈ toCone.pts, (∀ c, toCone.EqnCondition y (sumEqRange field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, sumEqRange value y c = 0 → sumEqRange field y c = 0) ∧
    (∃ c, sumEqRange field y c = y ∧ sumEqRange value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.EqnCondition y V → ∃ c, sumEqRange field y c = V) ↔ ∃ l, MvPolynomial.eval y (boundaryFrom l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def valuationBound_6 : Set (Space N) := {y ∈ C.pts | ∃ l, MvPolynomial.eval y (C.boundaryFrom l) ≠ 0}

def finrankEqLogHeight (y : Space N) (c : Fin n → Space C.R) : Fin (n + 1) → Space C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => sumEqRange C.value y (c j)

def BijectiveOfRealCondition (y : Space N) (c : Fin n → Space C.R) : Prop := y ∈ C.pts ∧ LinearIndependent ℂ (C.finrankEqLogHeight y c)

def logDetIdentity (δ : ℝ) (φ : Space N → ℝ) (y : Space N) (c : Fin n → Space C.R) : ℝ :=
  (1 + δ) * Real.log (cardEqT (C.finrankEqLogHeight y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (detIdentity y) + φ y

def ContinuousOnPtsCondition (K : Space N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.pts ∧
  (∀ y ∈ C.pts, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.BijectiveOfRealCondition (X t) (c t)) →
      fderivInProof (fun t => Real.log (cardEqT (C.finrankEqLogHeight (X t) (c t)))) z 1 = distBound_4 (Matrix.of (K (X z))) (deriv X z)

def DifferentiableOnBallCondition (X : ℂ → Space N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.valuationBound_6

def DerivCondition (x : Space N) (D : ℝ) : Prop := ∀ X, C.DifferentiableOnBallCondition X → X 0 = x → measurableEqCons x (deriv X 0) ≤ D

def SpaceAnalyticOnNhdCondition (δ : ℝ) (x : Space N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (c z)) →
    C.logDetIdentity δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.logDetIdentity δ 0 (X z) (c z)) 0 1

def ClosedBallPtsCondition (T : ℝ) (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (L : ℂ → Fin (n + 1) → Space C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts ∧ ∀ a b, L z a ⬝ᵥ C.finrankEqLogHeight (X z) (c z) b = if a = b then 1 else 0) ∧
    AnalyticOnNhdClosedBallCondition T X ∧ AnalyticOnNhdClosedBallCondition T c ∧ AnalyticOnNhdClosedBallCondition T L

def MatrixSubCondition (x : Space N) (A : ℝ) : Prop := ∀ c : Fin n → Space C.R, cardEqT (C.finrankEqLogHeight x c) ≤
  Real.exp A * detIdentity x ^ ((n + 1) * C.k) * cardEqT (Fin.cons x fun j => sumEqRange C.field x (c j) : Fin (n + 1) → Space N)

end Pair

structure ConeSpaceToConeEqnData (N n : ℕ) extends Pair N n where
  algebraicIndependentIdentity : Space N → Fin N → Fin N → ℂ
  fieldIdentityInl : toPair.ContinuousOnPtsCondition algebraicIndependentIdentity

namespace ConeSpaceToConeEqnData
variable (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ)

def natDegreeIdentity (y V : Space N) : ℝ :=
  (1 + δ) * distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V - ((n + 1) * (C.k + 1) - δ) * measurableEqCons y V + fderivInProof φ y V

def SpaceConsCondition (y : Space N) : Prop := ∃ c, C.BijectiveOfRealCondition y c ∧ ∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) < n ∧
  Real.exp (-φ y) * detIdentity y ^ ((n + 1) * (C.k + 1)) < cardEqT (C.finrankEqLogHeight y c)

def PtsCondition_2 : Prop := ContDiffOnCondition φ ∧ ∀ y ∈ C.pts, C.SpaceConsCondition δ φ y

def sInfPtsCondition (y : Space N) : ℝ := sInf {a | ∃ ψ, C.PtsCondition_2 δ ψ ∧ ψ y = a}

def ballLog (X : ℂ → Space N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.natDegreeIdentity δ φ (X z) (deriv X z)

def mvPolynomialInProof_4 (ε : ℝ) (X : ℂ → Space N) : ℝ := measurableEqCons (X 0) (deriv X 0) - C.ballLog δ φ X - ε * ballDetIdentity X

def NatAbsMinCondition (x : Space N) (X : ℂ → Space N) : Prop := C.toPair.DifferentiableOnBallCondition X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball 0 1)

def MvPolynomialCondition_5 (ε : ℝ) (x : Space N) (X : ℂ → Space N) : Prop :=
  C.NatAbsMinCondition x X ∧ ∀ Y, C.NatAbsMinCondition x Y → C.mvPolynomialInProof_4 δ φ ε Y ≤ C.mvPolynomialInProof_4 δ φ ε X

def IsHomogeneousPtsCondition (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.pts, detIdentity y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.BijectiveOfRealCondition y c →
    (∀ ξ : Space C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → detIdentity (fun j => ξ ⬝ᵥ sumEqRange C.value y (c j)) =
      distBound_4 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ cardEqT (C.finrankEqLogHeight y c)

end ConeSpaceToConeEqnData

def PairPtsCondition : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.pts, (∃ c, C.BijectiveOfRealCondition y c) ∧
  (∀ c, C.BijectiveOfRealCondition y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), sumEqRange C.value y b = a₀ • C.finrankEqLogHeight y c 0 +
      ∑ j, a j • sumEqRange C.value y (c j) ∧ sumEqRange C.field y b = a₀ • y + ∑ j, a j • sumEqRange C.field y (c j)) ∧
    (y ∈ C.valuationBound_6 ↔ C.OrthonormalCondition y (Fin.cons y fun j => sumEqRange C.field y (c j)))) ∧
  (y ∈ C.valuationBound_6 → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.valuationBound_6) ∧ ∃ A, ∀ᶠ x in 𝓝[C.pts] y, C.MatrixSubCondition x A) ∧
  ∀ (χ : Space n → Space N) (t₀ : Space n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.valuationBound_6 →
    (∀ᶠ t in 𝓝 t₀, C.OrthonormalCondition (χ t) (spaceInProof χ t)) → ∃ c : Space n → Fin n → Space C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.BijectiveOfRealCondition (χ t) (c t) ∧ ∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j)

def ConeCondition_2 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.ContinuousOnPtsCondition K

def SpaceContinuousOnCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), ContDiffOnCondition φ →
  (∃ H : Space N → Fin N → Fin N → ℂ, ContinuousOn H C.pts ∧ ∀ y ∈ C.pts, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.natDegreeIdentity δ φ y V = distBound_4 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.pts, |φ y| ≤ b ∧ ∀ V, |C.natDegreeIdentity δ φ y V| ≤ b * measurableEqCons y V ∧ |fderivInProof φ y V| ≤ b * measurableEqCons y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.natDegreeIdentity δ φ (c • y) (c • V + a • y) = C.natDegreeIdentity δ φ y V) ∧
  (∀ (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.BijectiveOfRealCondition (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.logDetIdentity δ φ (X t) (c t)) z ∧
      fderivInProof (fun t => C.logDetIdentity δ φ (X t) (c t)) z 1 = C.natDegreeIdentity δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (c z)) → C.ballLog δ φ X =
      Real.circleAverage (fun z => C.logDetIdentity δ φ (X z) (c z)) 0 1 - C.logDetIdentity δ φ (X 0) (c 0)

def SpaceIooCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), ContDiffOnCondition φ → ∃ b, ∀ x X,
  C.NatAbsMinCondition x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.NatAbsMinCondition x (fun z => X (r * z)) ∧
    ballDetIdentity (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, detIdentity (deriv X z) / detIdentity (X z) ∧
    |C.ballLog δ φ X - C.ballLog δ φ fun z => X (r * z)| ≤ b * ballDetIdentity X * (-Real.log r)

def PairSpaceCondition_3 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → Space N), ContinuousOnClosedBallCondition X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.ClosedBallPtsCondition T (fun z => X (r * z)) c L

def PairSpaceCondition_2 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → Space N) (Y : ℂ → Space N), (∀ i, C.DifferentiableOnBallCondition (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.valuationBound_6 → C.DifferentiableOnBallCondition Y

def SpacePtsCondition_4 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (D : ℝ), ContDiffOnCondition φ →
  x ∈ C.valuationBound_6 → C.toPair.DerivCondition x D → C.toPair.SpaceAnalyticOnNhdCondition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.MvPolynomialCondition_5 δ φ ε x X ∧
    ε * (1 + ballDetIdentity X) ≤ η ∧ C.ballLog δ φ X ≤ D

def RegularImpl : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (ε : ℝ) (X : ℂ → Space N),
  ContDiffOnCondition φ → 0 < ε → C.MvPolynomialCondition_5 δ φ ε x X →
    ∃ Y, ContinuousOnClosedBallCondition Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.pts

def PairAnalyticOnNhdCondition : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.ClosedBallPtsCondition T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.EqnCondition_2 T X B M → C.EqnCondition_2 T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.ClosedBallPtsCondition T' (fun z => exp (η z) • X z) c L'

def SpacePtsConditionCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), C.PtsCondition_2 δ φ →
  ∃ h, C.IsHomogeneousPtsCondition δ φ h

def SpacePtsConditionCondition_5 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), C.PtsCondition_2 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.ClosedBallPtsCondition T X c L → (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) → ∃ b : ℂ → Fin n → Space C.R, AnalyticOnNhdClosedBallCondition T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (sumEqRange C.field (X z) (b z j)) ≤ n ∧
      ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ cardEqT (C.finrankEqLogHeight (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => measurableEqCons (X t) (t • sumEqRange C.field (X t) (b t j))) z 1 ≤ A * (1 + ballDetIdentity X)

def PairSpaceCondition : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : Space N × Space C.R → Space N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = sumEqRange C.field y c) ∧ ∀ c ∈ closedBall (0 : Space C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.pts → E (y, c) ∈ insert 0 C.pts) ∧ (y ∈ C.valuationBound_6 → E (y, c) ∈ insert 0 C.valuationBound_6)

def ConeClosedBallCondition : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → Space C.R),
  C.ClosedBallPtsCondition T X c L → AnalyticOnNhdClosedBallCondition T b → AnalyticOnNhdClosedBallCondition T' (fun z => z • sumEqRange C.field (X z) (b z)) ∧
    ∃ Y, C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T' X (fun z => z • sumEqRange C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.valuationBound_6 → Y t z ∈ C.valuationBound_6

def SpaceCircleIntegrableCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (ρ T : ℝ), ContDiffOnCondition φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.ClosedBallPtsCondition T X c L → AnalyticOnNhdClosedBallCondition T V → C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T X V Y →
    CircleIntegrable (fun t => C.ballLog δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.ballLog δ φ (Y t)) 0 s ≤
      C.ballLog δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X z) (V z)) 0 1 + η)

def SpacePtsConditionCondition_4 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), 0 ≤ δ → C.PtsCondition_2 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.ClosedBallPtsCondition T X c L → C.EqnCondition_2 T X B M → C.NatAbsMinCondition x X →
    C.MatrixSubCondition x v → (∀ Y, C.NatAbsMinCondition x Y → C.mvPolynomialInProof_4 δ φ ε Y ≤ C.mvPolynomialInProof_4 δ φ ε X + θ) →
      -C.ballLog δ φ X - A * ε * (1 + ballDetIdentity X) - η - v ≤ φ x

def SpacePtsConditionCondition_2 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (D v : ℝ), 0 ≤ δ →
  C.PtsCondition_2 δ φ → x ∈ C.valuationBound_6 → C.toPair.DerivCondition x D → C.toPair.SpaceAnalyticOnNhdCondition δ x → C.MatrixSubCondition x v → -D - v ≤ φ x

end Arithmetic.Hyperbolic.Log
