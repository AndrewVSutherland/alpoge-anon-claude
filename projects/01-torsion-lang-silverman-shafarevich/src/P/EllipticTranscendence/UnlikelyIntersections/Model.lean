import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ContainsSpecialLinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds

open Metric Polynomial JInvariantUnlikelyIntersections JInvariantUnlikelyIntersections.H

noncomputable section

def intermediateFieldAlgebraicNumbers_2 (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def submoduleInProof_24 : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖upperHalfPlaneOfComplex z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖upperHalfPlaneOfComplex z‖ ≤ ‖deriv upperHalfPlaneOfComplex z‖) ∧
  (∀ z ∈ HsInProof, upperHalfPlaneOfComplex z ≠ 0 → upperHalfPlaneOfComplex z ≠ 1728 → deriv upperHalfPlaneOfComplex z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, intermediateFieldAlgebraicNumbers_2 z ∧ upperHalfPlaneOfComplex z = x) ∧
  (∀ z ∈ HsInProof, modularFormDiscriminant_2 z ≠ 0) ∧ DifferentiableOn ℂ modularFormDiscriminant_2 HsInProof ∧ ∀ z ∈ HsInProof, ∀ e : ℤ, modularFormDiscriminant_2 (z + e) = modularFormDiscriminant_2 z
def CoeffEvalCondition (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def mvPolynomialInProof_209 {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def uniformPointsIffValuationSubring : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → IntermediateFieldFiniteDimensional δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), NatDegreeCoeffCondition_13 δ G ∧ mvPolynomialInProof_209 i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        CoeffEvalCondition G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def IsOpenConvexCondition : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def MatrixIsOpenCondition_3 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (matrixInProof_24 : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), CoeffEvalCondition G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ matrixInProof_24 Ω → (∀ u ∈ Ω, matrixInProof_24 u ∉ S) → DifferentiableOnEvalEvalCondition G matrixInProof_24 Ω β →
    DifferentiableOnEvalEvalCondition G matrixInProof_24 Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, upperHalfPlaneOfComplex (β u) = upperHalfPlaneOfComplex (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = algebraMapInProof_7 γ (β u))
def MatrixIsOpenCondition_2 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (matrixInProof_24 : ℂ → ℂ) (Ω : Set ℂ), CoeffEvalCondition G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ matrixInProof_24 Ω → (∀ u ∈ Ω, matrixInProof_24 u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ HsInProof,
      evalEval (matrixInProof_24 u) (upperHalfPlaneOfComplex z) G = 0 → ∃ β, DifferentiableOnEvalEvalCondition G matrixInProof_24 Ω β ∧ β u = z
def IdealMvPolynomialCondition_2 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → mvPolynomialInProof_209 i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ mvPolynomialAeval_3 p →
      ∀ u ∈ Ω, x u ∈ mvPolynomialAeval_3 p
def DifferentiableOnBallCondition_14 : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ HsInProof) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), intermediateFieldAlgebraicNumbers_2 z → ‖algebraMapInProof_7 γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ HsInProof, algebraMapInProof_7 (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + eeImpl (m * u₀)) (‖eeImpl (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + eeImpl (m * u₀)) (‖eeImpl (m * u₀)‖ / 2), s + eeImpl (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + eeImpl (m * u₀))‖ / ‖eeImpl (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + eeImpl (m * u)) = u ∧
      ‖eeImpl (m * u) - eeImpl (m * u₀)‖ ≤ ‖eeImpl (m * u₀)‖ / 4
def ContainsSpecialLinearBallCondition (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def ContainsSpecialLinearBallCondition_2 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), ContainsSpecialLinearImpl M → NatDegreeCoeffCondition_13 M G → CoeffEvalCondition G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → DifferentiableOnEvalEvalCondition G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), intermediateFieldAlgebraicNumbers_2 (β t)) → ∀ t ∈ ball c (ρ / T 3 M), ContainsSpecialLinearBallCondition M (β t)
def factorialContainsSpecialLinear (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + eeImpl (((12 * M.factorial : ℕ) : ℂ) * u)
def ContainsSpecialLinearMvPolynomial_6 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), ContainsSpecialLinearImpl M → NatDegreeCoeffCondition_13 M G → CoeffEvalCondition G S →
    (∀ u ∈ mvPolynomialInProof_2 a b, factorialContainsSpecialLinear M s u ∉ S) → DifferentiableOnEvalEvalCondition G (factorialContainsSpecialLinear M s) (mvPolynomialInProof_2 a b) β →
    (∃ u ∈ DisjointSubgroupEquivCondition a b 100, intermediateFieldAlgebraicNumbers_2 (β u)) → ∃ e : ℤ, ∀ u ∈ mvPolynomialInProof_2 a b, β (u + 1) = β u + e
def ContainsSpecialLinearMvPolynomial_7 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), ContainsSpecialLinearImpl M → NatDegreeCoeffCondition_13 M G →
    CoeffEvalCondition G S → (∀ u ∈ mvPolynomialInProof_2 a b, factorialContainsSpecialLinear M s u ∉ S) → DifferentiableOnEvalEvalCondition G (factorialContainsSpecialLinear M s) (mvPolynomialInProof_2 a b) β →
    (∀ u ∈ mvPolynomialInProof_2 a b, β (u + 1) = β u + e) → (∃ u ∈ DisjointSubgroupEquivCondition a b ((M : ℝ) ^ 4), intermediateFieldAlgebraicNumbers_2 (β u)) →
      ∀ u ∈ DisjointSubgroupEquivCondition a b ((M : ℝ) ^ 4), ContainsSpecialLinearBallCondition M (β u)
def ContainsSpecialLinearCardCondition_7 : Prop :=
  ∀ (M : ℕ) (S subringMvPolynomial : Finset ℂ), ContainsSpecialLinearImpl M → S.Nonempty → S.card ≤ M → (∀ t ∈ subringMvPolynomial, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ subringMvPolynomial, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def MvPolynomialCardCondition_55 (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      MvPolynomialSubmoduleSubgroupData (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def MvPolynomialEvalCondition_24 {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def ContainsSpecialLinearCardCondition_50 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    ContainsSpecialLinearImpl M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, NatDegreeCoeffCondition_13 M (G k)) →
    (∀ k ∈ S₀, DifferentiableOnEvalEvalCondition (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, upperHalfPlaneOfComplex (β u k) ≠ 0 ∧ upperHalfPlaneOfComplex (β u k) ≠ 1728) → MvPolynomialEvalCondition_24 S₀ β (ball c ρ) →
      MvPolynomialCardCondition_55 M S₀ β (ball c (ρ / 16))
def ContainsSpecialLinearCardCondition_48 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), ContainsSpecialLinearImpl M → S₀.card ≤ 4 → (∀ k ∈ S₀, NatDegreeCoeffCondition_13 M (G k)) →
    (∀ k ∈ S₀, DifferentiableOnEvalEvalCondition (G k) (factorialContainsSpecialLinear M s) (mvPolynomialInProof_2 a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ mvPolynomialInProof_2 a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ mvPolynomialInProof_2 a b, upperHalfPlaneOfComplex (β u k) ≠ 0 ∧ upperHalfPlaneOfComplex (β u k) ≠ 1728) → MvPolynomialEvalCondition_24 S₀ β (mvPolynomialInProof_2 a b) →
      MvPolynomialCardCondition_55 M S₀ β (DisjointSubgroupEquivCondition a b 2)
def OverIndepCondition : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : cardCharZero n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ HsInProof) →
    (∀ u ∈ Ω, ballInProof (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, upperHalfPlaneOfComplex (β u i) ≠ upperHalfPlaneOfComplex (β u' i)) → MvPolynomialEvalCondition_24 S₀ β Ω
structure ModelInProof (M : ℕ) {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  matrixSubmoduleZMod : G i = X - Polynomial.C X
  hMem_19 : ∀ k ∈ C.S, NatDegreeCoeffCondition_13 M (G k)
  reg : ∀ k ∈ C.S, CoeffEvalCondition (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  isOpenIsPreconnected : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def IdealMvPolynomialCondition_110 : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : MvPolynomialPolynomialConstBallData n) (i : Fin n), ContainsSpecialLinearImpl M → n ≤ M →
    δ ≤ M → p.IsPrime → IntermediateFieldFiniteDimensional δ p → C.V = mvPolynomialAeval_3 p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, ModelInProof M C i G S
def MatrixContainsSpecialLinearCondition_7 : Prop :=
  ∀ (M n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (matrixInProof_24 : ℂ → ℂ)
    (Ω U : Set ℂ), ContainsSpecialLinearImpl M → n ≤ M → ModelInProof M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ matrixInProof_24 Ω → (∀ u ∈ Ω, matrixInProof_24 u ∉ S) →
      ∃ BsImpl : Finset (ℂ → Fin n → ℂ), BsImpl.card ≤ M ^ M ∧
        (∀ β ∈ BsImpl, (∀ k ∈ C.S, DifferentiableOnEvalEvalCondition (G k) matrixInProof_24 Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, ballInProof (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, intermediateFieldAlgebraicNumbers_2 (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = matrixInProof_24 u → ∃ β ∈ BsImpl, x = ballInProof (β u)
def ContainsSpecialLinearModelCondition_2 (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, ContainsSpecialLinearBallCondition M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ MvPolynomialCardCondition_55 M S₀ β U
def ContainsSpecialLinearModelCondition : Prop :=
  ∀ (M n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (subringMvPolynomial : Finset (Fin n → ℂ)), ContainsSpecialLinearImpl M → n ≤ M → ModelInProof M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : cardCharZero n, Over P C → Indep P S₀) → (∀ x ∈ subringMvPolynomial, x ∈ C.V) →
      ∃ (valueEqZero_27 : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        valueEqZero_27.card ≤ iteratedTower 5 M ∧ Ps.card ≤ iteratedTower 5 M ∧ (∀ P ∈ Ps, ContainsSpecialLinearModelCondition_2 M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ subringMvPolynomial, x ∈ valueEqZero_27 ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = ballInProof (P.1 u)

def EvalEvalCondition_7 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (subringMvPolynomial : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ subringMvPolynomial, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ subringMvPolynomial, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 0 (x u))) → (i' = k' → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → MvPolynomialSmallAevalIsLeftData z δ (subringMvPolynomial : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (matrixInProof_121 S i k i' k') ℂ,
        (∃ α ∈ antidiagonalTupleFilter J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ subringMvPolynomial, ∑ α ∈ antidiagonalTupleFilter J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : matrixInProof_121 S i k i' k' => τ u s) (Q α) * mvPowerSeries_8 (x u) α = 0
def ContainsSpecialLinearCardCondition_49 : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), ContainsSpecialLinearImpl M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : CardCarrier_4 (z - 1)) → ℂ → AntidiagonalTupleCarrier J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardCarrier_4 (z - 1), Fintype.card (AntidiagonalTupleCarrier J'.1 δ') ≤ m) → iteratedTower 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → MvPolynomialTotalDegreeCondition_21 z δ' c x U →
      FrameTopSideSideData c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (antidiagonalTupleInProof δ' ε : ℝ) + 2))) U →
        MvPolynomialSmallAevalIsLeftData (z - 1) (antidiagonalTupleInProof δ' ε) U x
def MatrixDetCondition_15 : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → DetCondition g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def ContainsSpecialLinearCondition_19 : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    ContainsSpecialLinearImpl M → 1 ≤ h → h ≤ M → ContainsSpecialLinearModelCondition_2 M S (matrixInProof_121 S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ subringMvPolynomial : Finset ℂ, (∀ u ∈ subringMvPolynomial, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        DetCondition g (β u i) (β u k) ∧ DetCondition g' (β u i') (β u k') ∧
        (i = k → MatrixScalarCondition g) ∧ (i' = k' → MatrixScalarCondition g')) →
      (subringMvPolynomial.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def ContainsSpecialLinearCardCondition_25 : Prop := IdealMvPolynomialCondition_110 → ContainsSpecialLinearModelCondition → ContainsSpecialLinearCondition_19 → IdealMvPolynomialCondition_66

def AlgebraicIndependentIsAlgebraic_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x → IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y →
          (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x).natDegree ≤ m → (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y).natDegree ≤ m →
            ¬ IsCMImpl x → DiscriminantCondition N x y → (N : ℝ) ≤ (2 * A * m) ^ zilberPinkHeightsIdentity B) ∧
        ∀ x : ℂ, IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x → (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x).natDegree ≤ m → IsCMImpl x →
          DiscriminantCondition_3 ((2 * A * m) ^ zilberPinkHeightsIdentity B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ zilberPinkHeightsIdentity B ∧ DiscriminantCondition N x x
def addSubgroupLam : Prop := IdealMvPolynomialCondition_66 → AlgebraicIndependentIsAlgebraic_2 → SubringConditionCondition ∧ IntermediateFieldIntermediateField_2

end

end ModularRelationBounds
