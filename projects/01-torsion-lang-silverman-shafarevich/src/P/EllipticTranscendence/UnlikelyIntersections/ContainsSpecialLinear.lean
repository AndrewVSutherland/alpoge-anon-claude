import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IteratedTower
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP
import P.EllipticTranscendence.PeriodLattices.ToC
import P.EllipticTranscendence.PeriodLattices.IsCMConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds

open Metric Polynomial JInvariantUnlikelyIntersections

noncomputable section

def ContainsSpecialLinearImpl (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (iteratedTower k M : ℝ)

def NatDegreeCoeffCondition_13 (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def AlgImpl (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, NatDegreeCoeffCondition_13 e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def ballInProof_11 (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def AtTopHQCondition (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def AlgBallCondition : Prop :=
  (∀ e e' g, e ≤ e' → AlgImpl e g → AlgImpl e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → AlgImpl e g → AlgImpl e g') ∧
  (∀ c : ℂ, AlgImpl 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → AlgImpl e g → AlgImpl e (fun t => c * g t)) ∧
  (∀ e g, AlgImpl e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → AlgImpl e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → NatDegreeCoeffCondition_13 e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      AlgImpl e (fun t => g (c + ρ * t))
def AlgDerivCondition : Prop :=
  ∀ e f g, 2 ≤ e → AlgImpl e f → AlgImpl e g →
    AlgImpl (e ^ 7) (fun t => f t + g t) ∧ AlgImpl (e ^ 7) (fun t => f t - g t) ∧
      AlgImpl (e ^ 7) (fun t => f t * g t) ∧ AlgImpl (e ^ 7) (deriv f)
def DifferentiableOnBallCondition_17 : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → NatDegreeCoeffCondition_13 e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ ballInProof_11 e / d * ‖g t‖
def AlgCardCondition_3 : Prop :=
  ∀ e g, AlgImpl e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AtTopHQCondition S d t → ‖deriv g t‖ ≤ ballInProof_11 e / d * ‖g t‖

def differentiableAtDeriv {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def MvPolynomialSubtypeCondition {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, MvPolynomialSubtypeCondition C t k (differentiableAtDeriv U i j)
def CardCondition_7 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → MvPolynomialSubtypeCondition C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def hasSumTerm : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    MvPolynomialSubtypeCondition C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def CardAlgCondition_2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, AlgImpl e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AtTopHQCondition S d t →
          MvPolynomialSubtypeCondition (ballInProof_11 (e ^ 49 ^ k) / d) t k U
def SubMatrixRelEqCases {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def IteratedDerivRangeCondition (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → AtTopHQCondition S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def CardAlgCondition {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, AlgImpl M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AtTopHQCondition S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def ContainsSpecialLinearCardCondition_8 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), ContainsSpecialLinearImpl M → CardAlgCondition M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ iteratedTower 6 M ∧
      ∀ Y, SubMatrixRelEqCases N Y → IteratedDerivRangeCondition (iteratedTower 6 M) r S (Y a₀)
def EvalPderivCondition_2 (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def ContainsSpecialLinearCardCondition_11 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), ContainsSpecialLinearImpl M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → IteratedDerivRangeCondition M r S f → EvalPderivCondition_2 (T 3 M) 32 f 0 (1 / 2)
def modularFormDiscriminant_2 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def submoduleMatrix_16 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def DifferentiableOnBallCondition_13 : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ HsInProof) →
    (∀ t ∈ ball (0 : ℂ) 1, upperHalfPlaneOfComplex (β t) ≠ 0 ∧ upperHalfPlaneOfComplex (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        SubMatrixRelEqCases (fun a b t => submoduleMatrix_16 (deriv (fun s => upperHalfPlaneOfComplex (β s)) t / upperHalfPlaneOfComplex (β t))
          (deriv (fun s => upperHalfPlaneOfComplex (β s)) t / (upperHalfPlaneOfComplex (β t) - 1728)) a b) Y ∧
        SubMatrixRelEqCases (fun a b t => submoduleMatrix_16 (deriv (fun s => upperHalfPlaneOfComplex (β s)) t / upperHalfPlaneOfComplex (β t))
          (deriv (fun s => upperHalfPlaneOfComplex (β s)) t / (upperHalfPlaneOfComplex (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = modularFormDiscriminant_2 (β t) ∧ Y' 0 t = β t * Y 0 t
def ContainsSpecialLinearCardCondition_51 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), ContainsSpecialLinearImpl M →
    Fintype.card ι ≤ M → (∀ j, CardAlgCondition M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, CardAlgCondition (iteratedTower 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, SubMatrixRelEqCases (N j) (Y j)) → SubMatrixRelEqCases N' (fun a t => ∏ j, Y j (a j) t)
def DifferentiableOnEvalEvalCondition (G : ℂ[X][X]) (matrixInProof_24 : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ HsInProof) ∧ ∀ u ∈ Ω, evalEval (matrixInProof_24 u) (upperHalfPlaneOfComplex (β u)) G = 0
def mvPolynomialEval_2 {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, modularFormDiscriminant_2 (β k u) ^ E
def MvPolynomialContainsSpecialLinear : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), ContainsSpecialLinearImpl M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, NatDegreeCoeffCondition_13 M (G k)) →
    (∀ k, DifferentiableOnEvalEvalCondition (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, upperHalfPlaneOfComplex (β k t) ≠ 0 ∧ upperHalfPlaneOfComplex (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      EvalPderivCondition_2 (T 14 M) 32 (mvPolynomialEval_2 M Q β) c (ρ / 2)
def ContainsSpecialLinearCondition_4 : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), ContainsSpecialLinearImpl M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → EvalPderivCondition_2 M 4 f c ρ → JInvariantUnlikelyIntersections.A.DifferentiableOnBallCondition_3 M ((M : ℝ) ^ 3) ρ f c

def Vleft : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), ContainsSpecialLinearImpl M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (naturalInProof_46 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball naturalInProof_46 (JInvariantUnlikelyIntersections.A.aevalIdentity_4 μ κ * ρ), JInvariantUnlikelyIntersections.A.DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball naturalInProof_46 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η (ball naturalInProof_46 (JInvariantUnlikelyIntersections.A.aevalIdentity_4 μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def Vright : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), ContainsSpecialLinearImpl M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      MvPolynomialSubmoduleSubgroupData F r (η / 2) U N → MvPolynomialSubmoduleSubgroupData c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      MvPolynomialSubmoduleSubgroupData F r η U N → MvPolynomialSubmoduleSubgroupData c r η U N
def mvPolynomialInProof_2 (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def DisjointSubgroupEquivCondition (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def PderivGtCondition (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (mvPolynomialInProof_2 α β) ∧ ∀ u ∈ mvPolynomialInProof_2 α β, φ (u + 1) = φ u
def traceEqZero (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * eeImpl (-(k : ℂ) * (x + y * Complex.I))
def MvPolynomialHasSumCondition : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), PderivGtCondition α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, traceEqZero φ y' k = traceEqZero φ y k) ∧
    (∀ u ∈ mvPolynomialInProof_2 α β, HasSum (fun k : ℤ => traceEqZero φ y k * eeImpl ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖traceEqZero φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def MvPolynomialIccCondition (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, PderivGtCondition α β (φ i)) ∧ ∀ u ∈ mvPolynomialInProof_2 α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def IccEvalCondition_2 (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → EvalPderivCondition_2 M 4 f u ρ
def iccEval_2 (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def iccEvalEval (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ iccEval_2 M, (P k).eval u * eeImpl ((k : ℂ) * u)
def ContainsSpecialLinearNatDegree : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), ContainsSpecialLinearImpl M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → MvPolynomialIccCondition M α β f →
    IccEvalCondition_2 M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ DisjointSubgroupEquivCondition α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - iccEvalEval M P w‖ ≤ η * m
def ContainsSpecialLinearCardCondition_47 : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), ContainsSpecialLinearImpl M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ iccEval_2 M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ iccEval_2 M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖iccEvalEval M (P α) u - (P α k).eval u * eeImpl ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖eeImpl ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖iccEvalEval M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖eeImpl ((k : ℂ) * u)‖)
def ContainsSpecialLinearCardCondition_6 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), ContainsSpecialLinearImpl M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, EvalPderivCondition_2 M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def ContainsSpecialLinearCardCondition_9 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), ContainsSpecialLinearImpl M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, MvPolynomialIccCondition M α β (fun u => c a u i)) →
    (∀ a i, IccEvalCondition_2 M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ mvPolynomialInProof_2 α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData c r η (DisjointSubgroupEquivCondition α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end ModularRelationBounds
