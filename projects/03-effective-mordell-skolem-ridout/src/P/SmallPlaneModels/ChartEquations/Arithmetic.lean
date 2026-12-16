module
public import P.SmallPlaneModels.DifferentialsAndResidues.Submodule

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def CoeffCondition_5 (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def rangeNatDegree_3 [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def ArithmeticCondition_17 (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def arithmeticInProof_28 {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def submoduleSubalgebraOpens (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def resultantDerivative (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def matrixCharpoly_2 [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def matrixCharpoly [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (matrixCharpoly r (matrixCharpoly_2 r B)).comp B

def consMatrixCharpoly [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((matrixCharpoly r (matrixCharpoly_2 r B)).eval 0) (consMatrixCharpoly r (matrixCharpoly_2 r B))

def natDegreeLeadingCoeff {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section MvPolynomialPolynomialConstBallData

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def WithZeroExpCondition (A : Dv k L) (s : L) (P : valuationSubringInProof k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure TranscendentalTranscendentalMonic (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  intermediateFieldEqTop : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def MvPolynomialSubtypeCondition (x y : L) (G : k[X][Y]) (P : valuationSubringInProof k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def arithmeticInProof_6 (s : Fin 3 → L) : L := s 1 / s 0

def arithmeticInProof_10 (s : Fin 3 → L) : L := s 2 / s 0

structure CommGroupTopologicalSpaceOpenData (A : Dv k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ pImpl A
  free : ∀ P, WithZeroExpCondition A (s 0) P ∨ WithZeroExpCondition A (s 1) P
  transcendental : Transcendental k (arithmeticInProof_6 s)
  intermediateFieldEqTop : adjoin k {arithmeticInProof_6 s, arithmeticInProof_10 s} = ⊤

structure CoeffConditionNatDegreeMvData (A : Dv k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends CommGroupTopologicalSpaceOpenData A s where
  finsuppEqAdd : TranscendentalTranscendentalMonic (arithmeticInProof_6 s) (arithmeticInProof_10 s) G
  coeffConditionNatDegree : CoeffCondition_5 G.natDegree G
  mvPolynomialInProof_17 : CoeffSubfieldCondition k (arithmeticInProof_6 s)

def natDegreeAevalAeval (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G)

def arithmeticInProof_11 {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => arithmeticInProof_28 e (la i)

end MvPolynomialPolynomialConstBallData

end Arithmetic.CurveReduction
