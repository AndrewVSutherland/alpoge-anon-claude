import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev FlipCondition (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def totalDegreeEqElim (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def cjImpl (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def Jm (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def MatrixSingleCondition (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def arithmeticEqMvPolynomial (A : E n →L[ℝ] E n) : FlipCondition n := Matrix.of fun i j => A (Pi.single j 1) i
def normLeSingle (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + Jm n ∘L X ∘L Jm n)

def pull (A : E n →L[ℝ] E n) (g : FlipCondition n) : FlipCondition n := (arithmeticEqMvPolynomial A)ᵀ * g * (arithmeticEqMvPolynomial A).map (starRingEnd ℂ)

def primrecGtEncode {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def isPullbackSpec {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure NormedAddCommGroupNormedSpaceCond (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  degreeEqMonomial : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  eeImpl : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  condInr : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  hValueEqZero_10 : ∀ X, i X degreeEqMonomial = 0
  cyc : ∀ W : Submodule ℂ V, degreeEqMonomial ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  hEqInProof_13 : ∀ A, Γ A degreeEqMonomial = degreeEqMonomial
  hMulIdentity_3 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  ofRealIdentity_5 : ∀ ξ u v, q (e ξ u) v = q u (e (cjImpl ξ) v)
  submoduleMatrix_20 : ∀ X u v, q (i X u) v = q u (i X v)
  hStarRingEndIdentity : ∀ u v, starRingEnd ℂ (q u v) = q v u
  topEqOne_2 : q ((List.ofFn fun j => e (totalDegreeEqElim j)).prod degreeEqMonomial) ((List.ofFn fun j => e (totalDegreeEqElim j)).prod degreeEqMonomial) = 1

namespace NormedAddCommGroupNormedSpaceCond
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

def top : V := (List.ofFn fun j => G.e (totalDegreeEqElim j)).prod G.degreeEqMonomial
def a (j : Fin n) : V →L[ℂ] V := G.e (totalDegreeEqElim j)
def b (j : Fin n) : V →L[ℂ] V := G.e (cjImpl (totalDegreeEqElim j))
def lieLeNorm (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def singleInProof_2 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.lieLeNorm (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.singleInProof_2 (Pi.single j 1)
def aevalEqPolynomial (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (totalDegreeEqElim j ∘L X) * G.a' j + G.e (cjImpl (totalDegreeEqElim j) ∘L X) * G.b' j)
def flipCondition (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (totalDegreeEqElim j ∘L normLeSingle X) * G.a' j
def flipCondition_2 (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (cjImpl (totalDegreeEqElim j) ∘L normLeSingle X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : FlipCondition n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : FlipCondition n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : FlipCondition n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : FlipCondition n) : V →L[ℂ] V := mvPolynomialPolynomial_3 n (G.T g)
def ContDiffAtCondition_4 (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def contDiffAtInProof_3 (f : E n → V) (y : E n) : V := ∑ j, G.a j (primrecGtEncode j f y)
def linearEquivOfLinearMap (f : E n → V) (y : E n) : V := ∑ j, G.b j (isPullbackSpec j f y)
def contDiffAtInProof (f : E n → V) (y : E n) : V := G.contDiffAtInProof_3 f y + G.linearEquivOfLinearMap f y

end NormedAddCommGroupNormedSpaceCond

def NormedAddCommGroupNormedSpace_22 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : NormedAddCommGroupNormedSpaceCond n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V), p n V G

def ContDiffAtCondition_3 : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (NormedAddCommGroupNormedSpaceCond n (Fin m → ℂ))

def ContinuousLinearMapContDiffCondition : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, MatrixSingleCondition A → G.Γ A G.top = (arithmeticEqMvPolynomial A).det • G.top ∧ A.det = ‖(arithmeticEqMvPolynomial A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.lieLeNorm (A w) = G.lieLeNorm w * G.Γ A) ∧ ∀ B g, MatrixSingleCondition B → pull (A ∘L B) g = pull B (pull A g)

def SingleCondition : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.lieLeNorm w + G.lieLeNorm w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.singleInProof_2 w + G.singleInProof_2 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.ContDiffAtCondition_4 (G.lieLeNorm w) (G.singleInProof_2 w) ∧
    G.lieLeNorm w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.aevalEqPolynomial X * G.e ξ - G.e ξ * G.aevalEqPolynomial X = G.e (ξ ∘L X)) ∧ (∀ X, G.aevalEqPolynomial X G.degreeEqMonomial = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.aevalEqPolynomial X = G.aevalEqPolynomial X' * G.Γ A ∧
    (MatrixSingleCondition A → G.Γ A * G.flipCondition X = G.flipCondition X' * G.Γ A ∧ G.Γ A * G.flipCondition_2 X = G.flipCondition_2 X' * G.Γ A)) ∧
  G.N = -I • G.aevalEqPolynomial (Jm n) ∧ G.h = G.aevalEqPolynomial (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, submoduleInProof_3 G.N (G.a j) 1 ∧ submoduleInProof_3 G.N (G.b j) (-1) ∧ submoduleInProof_3 G.N (G.a' j) (-1) ∧ submoduleInProof_3 G.N (G.b' j) 1 ∧
    submoduleInProof_3 G.h (G.a j) 1 ∧ submoduleInProof_3 G.h (G.b j) 1 ∧ submoduleInProof_3 G.h (G.a' j) (-1) ∧ submoduleInProof_3 G.h (G.b' j) (-1)) ∧
  G.ContDiffAtCondition_4 G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, submoduleInProof_3 G.N (G.flipCondition X) (-2) ∧ G.ContDiffAtCondition_4 (G.flipCondition X) (G.flipCondition_2 X) ∧
    -I • G.aevalEqPolynomial (Jm n ∘L X - X ∘L Jm n) = (2 : ℂ) • (G.flipCondition X + G.flipCondition_2 X)

def PosDefCommuteCondition : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∀ g : FlipCondition n, g.PosDef → SubmoduleNilIsNilpotentPeriodData (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.ContDiffAtCondition_4 (G.L g) (-G.L g) ∧ G.ContDiffAtCondition_4 (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, MatrixSingleCondition A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def starInProof (g : FlipCondition n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def DetPullCondition : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, MatrixSingleCondition A → A.det = ‖(arithmeticEqMvPolynomial A).det‖ ^ 2 ∧ (∀ w, A w = arithmeticEqMvPolynomial A *ᵥ w) ∧
    (∀ B, arithmeticEqMvPolynomial (A ∘L B) = arithmeticEqMvPolynomial A * arithmeticEqMvPolynomial B) ∧ (∀ X, normLeSingle (A ∘L X) = A ∘L normLeSingle X ∧ normLeSingle (X ∘L A) = normLeSingle X ∘L A) ∧ normLeSingle A = 0 ∧
    ∀ g : FlipCondition n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, starInProof (pull A g) w = starInProof g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : FlipCondition n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, MatrixSingleCondition A ∧ MatrixSingleCondition A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), normLeSingle (a • X + Y) = a • normLeSingle X + normLeSingle Y ∧ normLeSingle (normLeSingle X) = normLeSingle X

def PosDefCommuteCondition_2 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∀ g : FlipCondition n, g.PosDef → AevalLagrangeCondition n (G.T g) ∧ G.ContDiffAtCondition_4 (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def PosDefStarCondition_2 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∀ (g : FlipCondition n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, starInProof g (normLeSingle X w) ≤ c ^ 2 * starInProof g w) → ∀ u,
    (G.q (G.flipCondition X u) (G.σ g (G.flipCondition X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def TopCondition_2 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => AevalLagrangeCondition n (G.N - G.h) ∧ AevalLagrangeCondition n (G.N + G.h) ∧
  (∀ u, degreeOfEqMinpoly n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, degreeOfEqMinpoly n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → degreeOfEqMinpoly n 1 (G.N + G.h) u = u → u = G.lieLeNorm (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.lieLeNorm w G.top) = w j • G.top ∧ G.b' j (G.lieLeNorm w G.top) = 0) ∧
  (∀ X, degreeOfEqMinpoly n 1 (G.N - G.h) (G.flipCondition X G.top) = G.flipCondition X G.top ∧ degreeOfEqMinpoly n 1 (G.N + G.h) (G.flipCondition X G.top) = G.flipCondition X G.top ∧
    (G.flipCondition X G.top = 0 → normLeSingle X = 0)) ∧
  ∀ (g : FlipCondition n) w, G.L g (G.lieLeNorm w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def ContDiffAtCondition_2 : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.contDiffAtInProof_3 f) y ∧ ContDiffAt ℝ ∞ (G.linearEquivOfLinearMap f) y ∧ G.contDiffAtInProof (G.contDiffAtInProof f) y = 0 ∧ G.linearEquivOfLinearMap (G.linearEquivOfLinearMap f) y = 0 ∧
  G.N (G.contDiffAtInProof f y) - G.contDiffAtInProof (fun z => G.N (f z)) y = G.contDiffAtInProof_3 f y - G.linearEquivOfLinearMap f y ∧
  G.N (G.contDiffAtInProof_3 f y) - G.contDiffAtInProof_3 (fun z => G.N (f z)) y = G.contDiffAtInProof_3 f y ∧
  G.N (G.linearEquivOfLinearMap f y) - G.linearEquivOfLinearMap (fun z => G.N (f z)) y = -G.linearEquivOfLinearMap f y ∧
  G.h (G.contDiffAtInProof f y) - G.contDiffAtInProof (fun z => G.h (f z)) y = G.contDiffAtInProof f y ∧
  (∀ X, G.i X (G.contDiffAtInProof f y) + G.contDiffAtInProof (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.contDiffAtInProof (fun z => φ z • f z) y = φ y • G.contDiffAtInProof f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.contDiffAtInProof (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.contDiffAtInProof f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.linearEquivOfLinearMap (fun z => φ z • f z) y = φ y • G.linearEquivOfLinearMap f y + ∑ k, isPullbackSpec k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.linearEquivOfLinearMap (fun z => G.lieLeNorm (W z) (f z)) y + G.lieLeNorm (W y) (G.linearEquivOfLinearMap f y) = G.flipCondition (fderiv ℝ W y) (f y) ∧
    G.linearEquivOfLinearMap (fun z => G.flipCondition (fderiv ℝ W z) (f z)) y = G.flipCondition (fderiv ℝ W y) (G.linearEquivOfLinearMap f y)

def ContDiffAtFderivCondition : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.contDiffAtInProof (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.contDiffAtInProof f (τ y))

def IsCompactContDiffCondition {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def l2Impl {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def ContDiffAtCondition_7 : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), IsCompactContDiffCondition K f → IsCompactContDiffCondition K' f' →
  ∫ y, G.q (G.contDiffAtInProof f y) (f' y) = -∫ y, G.q (f y) (G.contDiffAtInProof f' y)

def NormedAddCommGroupNormedSpace_20 : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → IsCompactContDiffCondition K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → l2Impl u ≤ (∫ z, m z ∂ν) * l2Impl f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    IsCompactContDiffCondition (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure ContDiffTsupportCondition (κ : E n → ℝ) : Prop where
  test : IsCompactContDiffCondition (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  aevalIdentity_12 : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def normedAddCommGroupNormedSpace {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def NormedAddCommGroupNormedSpaceCond.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def CthickeningCondition : Prop := (∀ n, ∃ κ : E n → ℝ, ContDiffTsupportCondition κ) ∧ NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ κ, ContDiffTsupportCondition κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), IsCompactContDiffCondition K f → IsCompactContDiffCondition (cthickening ε K) (normedAddCommGroupNormedSpace κ ε f) ∧ IsCompactContDiffCondition (cthickening ε K) (G.hom κ ε f) ∧
    l2Impl (normedAddCommGroupNormedSpace κ ε f) ≤ l2Impl f ∧ l2Impl (G.hom κ ε f) ≤ C * ε * l2Impl f ∧ IsCompactContDiffCondition K (G.contDiffAtInProof f) ∧ G.contDiffAtInProof (normedAddCommGroupNormedSpace κ ε f) = normedAddCommGroupNormedSpace κ ε (G.contDiffAtInProof f) ∧
    normedAddCommGroupNormedSpace κ ε f - f = G.contDiffAtInProof (G.hom κ ε f) + G.hom κ ε (G.contDiffAtInProof f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), IsCompactContDiffCondition K' f' → normedAddCommGroupNormedSpace κ ε (c • f + f') = c • normedAddCommGroupNormedSpace κ ε f + normedAddCommGroupNormedSpace κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (normedAddCommGroupNormedSpace κ ε f y) (f' y) = ∫ y, G.q (f y) (normedAddCommGroupNormedSpace κ ε f' y)

def ContDiffAtCondition_6 : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ κ : E n → ℝ, ContDiffTsupportCondition κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), IsCompactContDiffCondition K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), IsCompactContDiffCondition K f →
    l2Impl (G.contDiffAtInProof fun y => b y (normedAddCommGroupNormedSpace κ ε f y) - normedAddCommGroupNormedSpace κ ε (fun z => b z (f z)) y) ≤ C * l2Impl f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), IsCompactContDiffCondition K f → l2Impl (G.contDiffAtInProof (normedAddCommGroupNormedSpace κ ε f)) ≤ C * l2Impl f ∧
    ∀ y, ‖normedAddCommGroupNormedSpace κ ε f y‖ ≤ C * l2Impl f ∧ ‖fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y‖ ≤ C * l2Impl f

def NormedAddCommGroupNormedSpace_24 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖isPullbackSpec j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end ProjectiveVarieties.Hodge
