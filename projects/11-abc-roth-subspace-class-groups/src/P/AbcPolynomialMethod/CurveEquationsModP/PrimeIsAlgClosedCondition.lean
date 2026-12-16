import P.AbcPolynomialMethod.CurveEquationsModP.IsAlgClosedPrimeCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

abbrev mvPolynomialInProof_148 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def wittVectorMvPolynomial_3 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (mvPolynomialInProof_148 K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def depthInProof_2 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] mvPolynomialInProof_148 K :=
  MvPolynomial.rename fun j => (j, 0)

def explicitBoundsCurves_5 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def explicitBoundsCurves_6 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * explicitBoundsCurves_5 a v.1

def mvPolynomialInProof_161 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def mvPolynomialAeval_11 (Δ : Arithmetic.D.subringInProof_4 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def mvPolynomialPolynomial_5 (G : (Arithmetic.D.subringInProof_4 K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def mvPolynomialAeval_15 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def mvPolynomialInProof_187 (a e : ℕ) (u : K[X][X]) : mvPolynomialInProof_148 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : mvPolynomialInProof_148 K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def mvPolynomialInProof_363 (p : ℕ) : mvPolynomialInProof_148 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def mvPolynomialInProof_433 (p a : ℕ) : mvPolynomialInProof_148 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : mvPolynomialInProof_148 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def mvPolynomialInProof_564 (p a N : ℕ) (q qs cardLeIntermediateField : K[X][X]) : mvPolynomialInProof_148 K :=
  mvPolynomialInProof_187 a (explicitBoundsCurves_9 p a N) q +
    mvPolynomialInProof_187 a (explicitBoundsCurves_9 p a N - (a + 1) * p) qs * mvPolynomialInProof_433 p a +
    mvPolynomialInProof_187 a (explicitBoundsCurves_9 p a N - 2 * p) cardLeIntermediateField * mvPolynomialInProof_363 p

end

def explicitBoundsCurves_13 {B : Type} [CommRing B] (matrixMulVec : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => matrixMulVec u
  | j + 2 => g * matrixMulVec (explicitBoundsCurves_13 matrixMulVec g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (matrixMulVec g * explicitBoundsCurves_13 matrixMulVec g u (j + 1))

def unfoldProjIdentity (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixMulVec : Derivation K B B)
    (g finsuppStrictBound u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-finsuppStrictBound) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * explicitBoundsCurves_13 matrixMulVec g u j

def derivationMvPolynomial_3 (p : ℕ) (K : Type) [CommRing K] : Derivation K (mvPolynomialInProof_148 K) (mvPolynomialInProof_148 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (mvPolynomialInProof_148 K)
    (mvPolynomialInProof_148 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : mvPolynomialInProof_148 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (mvPolynomialInProof_148 K)
        (mvPolynomialInProof_148 K))

structure RedAlgebraMapTagRedData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  wittVector_105 : MvPolynomialMonicMonicWittVectorData_2 a N EvalBallCondition
  lamArithmetic : ∃ (α β : K) (lam : Arithmetic.D.subringInProof_4 K),
    SubringLamOneLeWittVectorData a N (EvalBallCondition.map (MvPolynomial.map wittVector_23)) α β lam
  mvPolynomialEval_24 : MvPolynomial.eval ![0, 1] (Arithmetic.D.finrankBound (EvalBallCondition.map
    (MvPolynomial.map wittVector_23))
    (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23)))) ≠ 0
  isWeightedHomogeneousElimInr : C0.IsWeightedHomogeneous (explicitBoundsCurves_5 a) (p * (a * N))
  mvPolynomialEval_18 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K)
      (mvPolynomialInProof_161 EvalBallCondition)).coeff 1 =
    ∑ j, depthInProof_2 K (MvPolynomial.pderiv j
        (MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition)) ^ p) * MvPolynomial.X (j, 1) +
      depthInProof_2 K C0
  hMvPolynomialIdentity_2 : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map wittVector_23 (mvPolynomialInProof_161 EvalBallCondition))

def PrimeIsAlgClosedCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), RedAlgebraMapTagRedData p K a N EvalBallCondition C0 → 12 * a * N ^ 2 < p →
  OneLeTwoLeMonicAdjoinRootData p a N (mvPolynomialPolynomial_5 (EvalBallCondition.map (MvPolynomial.map wittVector_23))) b (mvPolynomialAeval_15 C0)
    (mvPolynomialAeval_11 (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23))
      (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23))))) →
  ∀ q qs cardLeIntermediateField R R' : K[X][X],
    ExplicitBoundsCondition_2 p (mvPolynomialPolynomial_5 (EvalBallCondition.map (MvPolynomial.map wittVector_23))) b
      (mvPolynomialAeval_15 C0)
      (mvPolynomialAeval_11 (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23))
        (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23))))) q qs cardLeIntermediateField R R' →
    ExplicitBoundsCurvesCondition p a N (explicitBoundsCurves_8 p N : ℤ) R R' →
    ArithmeticDeductionCondition a (explicitBoundsCurves_9 p a N : ℕ) q →
    ArithmeticDeductionCondition a ((explicitBoundsCurves_9 p a N : ℤ) - (a + 1) * p) qs →
    ArithmeticDeductionCondition a ((explicitBoundsCurves_9 p a N : ℤ) - 2 * p) cardLeIntermediateField →
    (mvPolynomialInProof_564 p a N q qs cardLeIntermediateField).IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
      (explicitBoundsCurves_9 p a N) ∧
    depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23))
          (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23))))) ^ p *
        mvPolynomialInProof_564 p a N q qs cardLeIntermediateField ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (explicitBoundsCurves_9 p a N + explicitBoundsCurves_8 p N),
        depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map (MvPolynomial.map wittVector_23))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K)
          (mvPolynomialInProof_161 EvalBallCondition)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (depthInProof_2 K (mvPolynomialInProof_161 (EvalBallCondition.map
        (MvPolynomial.map wittVector_23)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (wittVectorMvPolynomial_3 p K) (mvPolynomialInProof_161 EvalBallCondition)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic.D.finrankBound (EvalBallCondition.map
        (MvPolynomial.map wittVector_23))
        (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23)))) ≠ 0 →
      evalInProof_6 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalInProof_6 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (mvPolynomialInProof_363 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (mvPolynomialInProof_564 p a N q qs cardLeIntermediateField) ≠ 0

end ExplicitBounds.CurvesImpl
