import P.ArithmeticHyperbolicity.HyperbolicCones.Cone

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

def adjugateEqPerm {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def spaceInProof {n N : ℕ} (χ : Space n → Space N) (t : Space n) : Fin (n + 1) → Space N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (tendstoGtAtTop_3 j)

def DepLamAllDepData : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → Space N, (k.factorial : ℝ) * cardEqT B = detIdentity (adjugateEqPerm B) ∧ (0 < cardEqT B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, cardEqT (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * cardEqT B) ∧
  ∀ y : Space N, y ≠ 0 → (∀ V : Fin k → Space N,
      cardEqT (Fin.cons y V : Fin (k + 1) → Space N) ≤ detIdentity y ^ (k + 1) * ((∑ j, measurableEqCons y (V j)) / k) ^ k) ∧
    ∀ V, fderivInProof (fun z => Real.log (detIdentity z)) y V = measurableEqCons y V ∧ 0 ≤ measurableEqCons y V ∧ measurableEqCons y V ≤ detIdentity V / detIdentity y ∧
      ∀ c a : ℂ, c ≠ 0 → measurableEqCons (c • y) (c • V + a • y) = measurableEqCons y V

def ConeIsCompactCondition : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.pts | detIdentity y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.pts, ∀ V,
    C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.pts, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.pts ∧ ∀ V, C.EqnCondition y V → C.EqnCondition (c • y) V) ∧
    (∃ V : Fin n → Space N, C.OrthonormalCondition y (Fin.cons y V)) ∧
    (∀ B, C.OrthonormalCondition y B → ∀ V, C.EqnCondition y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → Space N, C.OrthonormalCondition y (Fin.cons y V) → ∃ χ : Space n → Space N, AnalyticAt ℂ χ 0 ∧
      spaceInProof χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.OrthonormalCondition (χ t) (spaceInProof χ t)) ∧
    ∀ (χ : Space n → Space N) (t₀ : Space n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.OrthonormalCondition (χ t) (spaceInProof χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.pts] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def ConeCondition_2 : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.ContinuousOnPtsCondition K

def SpaceContinuousOnCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), ContDiffOnCondition φ →
  (∃ H : Space N → Fin N → Fin N → ℂ, ContinuousOn H C.pts ∧ ∀ y ∈ C.pts, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.natDegreeIdentity δ φ y V = distBound_4 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.pts, |φ y| ≤ b ∧ ∀ V, |C.natDegreeIdentity δ φ y V| ≤ b * measurableEqCons y V ∧ |fderivInProof φ y V| ≤ b * measurableEqCons y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.natDegreeIdentity δ φ (c • y) (c • V + a • y) = C.natDegreeIdentity δ φ y V) ∧
  (∀ (X : ℂ → Space N) (B : ℂ → Fin (n + 1) → Space N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.OrthonormalCondition (X t) (B t)) → ContDiffAt ℝ 2 (fun t => logDetIdentity δ φ (X t) (B t)) z ∧
      fderivInProof (fun t => logDetIdentity δ φ (X t) (B t)) z 1 = C.natDegreeIdentity δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space N) (B : ℂ → Fin (n + 1) → Space N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (B z)) →
      C.ballLog δ φ X = Real.circleAverage (fun z => logDetIdentity δ φ (X z) (B z)) 0 1 - logDetIdentity δ φ (X 0) (B 0)

def SpaceDifferentiableOnCondition : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → Space N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball a s) → ∫ z in ball a s, detIdentity (deriv X z) / detIdentity (X z) ≤ L →
    s ^ 2 * (detIdentity (deriv X a) / detIdentity (X a)) ≤ b * ∫ z in ball a s, detIdentity (deriv X z) / detIdentity (X z)

def SpaceIooCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), ContDiffOnCondition φ → ∃ b, ∀ x X,
  C.NatAbsMinCondition x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.NatAbsMinCondition x (fun z => X (r * z)) ∧
    ballDetIdentity (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, detIdentity (deriv X z) / detIdentity (X z) ∧
    |C.ballLog δ φ X - C.ballLog δ φ fun z => X (r * z)| ≤ b * ballDetIdentity X * (-Real.log r)

def ClosedBallCondition : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), ContinuousOnClosedBallCondition f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, ContinuousOnClosedBallCondition g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def ClosedBallMatrixCondition : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), ContinuousOnClosedBallCondition P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, ContinuousOnClosedBallCondition U ∧ ContinuousOnClosedBallCondition W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def ConeSpaceCondition_2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → Space N), ContinuousOnClosedBallCondition X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.EqnCondition_2 T (fun z => X (r * z)) B L

def SpacePtsCondition_4 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (D : ℝ), ContDiffOnCondition φ →
  x ∈ C.pts → C.DerivCondition x D → C.SpaceAnalyticOnNhdCondition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.MvPolynomialCondition_5 δ φ ε x X ∧
    ε * (1 + ballDetIdentity X) ≤ η ∧ C.ballLog δ φ X ≤ D

def RegularImpl : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (ε : ℝ) (X : ℂ → Space N),
  ContDiffOnCondition φ → 0 < ε → C.MvPolynomialCondition_5 δ φ ε x X →
    ∃ Y, ContinuousOnClosedBallCondition Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.pts

def AnalyticOnNhdSphereCondition_2 : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def AnalyticOnNhdSphereCondition : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def ConeAnalyticOnNhdCondition : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.EqnCondition_2 T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.EqnCondition_2 T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (exp (η z) • X z) = 1) ∧ ballDetIdentity (fun z => exp (η z) • X z) ≤ ballDetIdentity X

def SpacePtsConditionCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), C.PtsCondition_2 δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.IsHomogeneousPtsCondition δ φ e σ c

def SpaceContDiffOnCondition : Prop := ∀ (N R : ℕ) (c : Space N → Fin R → Fin R → ℂ) (S : Set (Space N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → Space N) (η : ℂ → Space R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (Matrix.of (c (X t))) (η t))) z 1

def SpacePtsConditionCondition_3 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), C.PtsCondition_2 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.EqnCondition_2 T X B L → (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) → ∃ b : ℂ → Fin n → Space N, AnalyticOnNhdClosedBallCondition T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (b z j) ≤ n ∧ ∑ j, measurableEqCons (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ cardEqT (Fin.cons (X z) (b z) : Fin (n + 1) → Space N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => measurableEqCons (X t) (t • b t j)) z 1 ≤ A * (1 + ballDetIdentity X)

def EtaleCoordinates : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : Space N × (Fin (n + 1) → Space N) × Space (n + 1) → Space N, ∀ y B L, C.OrthonormalCondition y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : Space (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.pts ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def ConeClosedBallCondition : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.EqnCondition_2 T X B L →
  AnalyticOnNhdClosedBallCondition T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.EqnCondition (X z) (V z)) → ∃ Y, C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T' X V Y

def SpaceCircleIntegrableCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (ρ T : ℝ), ContDiffOnCondition φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.EqnCondition_2 T X B L → AnalyticOnNhdClosedBallCondition T V → C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T X V Y →
    CircleIntegrable (fun t => C.ballLog δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.ballLog δ φ (Y t)) 0 s ≤
      C.ballLog δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X z) (V z)) 0 1 + η)

def ballDetIdentity_2 {N : ℕ} (X V : ℂ → Space N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (detIdentity (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / detIdentity (X z)) • deriv X z) -
    measurableEqCons (X z) (V z) * detIdentity (deriv X z)) / detIdentity (X z)

def ConeAnalyticOnNhdCondition_2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.EqnCondition_2 T X B L → AnalyticOnNhdClosedBallCondition T V → C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => ballDetIdentity fun z => exp (-t * a z) • Y t z) 0 s ≤ ballDetIdentity X + s ^ 2 * (ballDetIdentity_2 X V a + η)

def SpaceClosedBallCondition : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → Space N) (A : ℝ), AnalyticOnNhdClosedBallCondition T X → AnalyticOnNhdClosedBallCondition T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1 ∧ measurableEqCons (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    ballDetIdentity_2 X V a ≤ (∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => measurableEqCons (X t) (V t)) z 1) + 2 * A * ballDetIdentity X

def SpacePtsConditionCondition_4 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ), 0 ≤ δ → C.PtsCondition_2 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.EqnCondition_2 T X B L → C.NatAbsMinCondition x X →
    (∀ Y, C.NatAbsMinCondition x Y → C.mvPolynomialInProof_4 δ φ ε Y ≤ C.mvPolynomialInProof_4 δ φ ε X + θ) →
      -C.ballLog δ φ X - A * ε * (1 + ballDetIdentity X) - η ≤ φ x

def SpacePtsConditionCondition_2 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (x : Space N) (D : ℝ), 0 ≤ δ →
  C.PtsCondition_2 δ φ → x ∈ C.pts → C.DerivCondition x D → C.SpaceAnalyticOnNhdCondition δ x → -D ≤ φ x

end Arithmetic.Hyperbolic
