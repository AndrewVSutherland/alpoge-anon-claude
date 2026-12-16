import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

abbrev MatrixDetCondition (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def wittVector (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (MatrixDetCondition K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def mvPolynomialInProof_77 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] MatrixDetCondition K := MvPolynomial.rename fun j => (j, 0)
def submoduleExpSym (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def mvPolynomialEval (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * submoduleExpSym a v.1
def mvPolynomialInProof_175 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def mvPolynomialAeval_8 (Δ : subringInProof_4 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def aevalNeZero (G : (subringInProof_4 K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def mvPolynomialAeval_18 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def sumMvPolynomial_2 (a e : ℕ) (u : K[X][X]) : MatrixDetCondition K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : MatrixDetCondition K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def LieCastCondition (p : ℕ) : MatrixDetCondition K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def mvPolynomialRangeCast (p a : ℕ) : MatrixDetCondition K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : MatrixDetCondition K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def rangeCast (p a N : ℕ) (q qs cardLeIntermediateField : K[X][X]) : MatrixDetCondition K :=
  sumMvPolynomial_2 a (arithmeticInProof_3 p a N) q + sumMvPolynomial_2 a (arithmeticInProof_3 p a N - (a + 1) * p) qs * mvPolynomialRangeCast p a + sumMvPolynomial_2 a (arithmeticInProof_3 p a N - 2 * p) cardLeIntermediateField * LieCastCondition p
end

def inlGtInr {B : Type} [CommRing B] (matrixMulVec : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => matrixMulVec u
  | j + 2 => g * matrixMulVec (inlGtInr matrixMulVec g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixMulVec g * inlGtInr matrixMulVec g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixMulVec : Derivation K B B) (g finsuppStrictBound u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-finsuppStrictBound) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * inlGtInr matrixMulVec g u j
def derivationInProof_12 (p : ℕ) (K : Type) [CommRing K] : Derivation K (MatrixDetCondition K) (MatrixDetCondition K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (MatrixDetCondition K) (MatrixDetCondition K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : MatrixDetCondition K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (MatrixDetCondition K) (MatrixDetCondition K))

def PrimeCharPCondition_192 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (submoduleExpSym a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (submoduleExpSym a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) f).coeff 0 = mvPolynomialInProof_77 K (MvPolynomial.map isReducedIdeal f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) f).coeff 1 =
      ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f) ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map isReducedIdeal f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : MvPolynomialMonicMonicWittVectorData a N EvalBallCondition
  data : ∃ (α β : K) (lam : subringInProof_4 K), SubringLamFormWittVectorData a N (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) α β lam
  hMvPolynomialNeZero : MvPolynomial.eval ![0, 1] (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (submoduleExpSym a) (p * (a * N))
  w1Impl : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1 =
      ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition)) ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0
  modularFormDiscriminant_2 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 EvalBallCondition))

def PrimeIsAlgClosedCondition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N EvalBallCondition C0 →
  ∃ b : K[X][X], MonicMonicDegDerivativeData p a N (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) b (mvPolynomialAeval_18 C0)
    (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))))

def PrimeIsAlgClosedCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N EvalBallCondition C0 → 12 * a * N ^ 2 < p →
  MonicMonicDegDerivativeData p a N (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) b (mvPolynomialAeval_18 C0)
    (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) →
  ∀ q qs cardLeIntermediateField R R' : K[X][X],
    InlCondition p (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) b (mvPolynomialAeval_18 C0)
      (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) q qs cardLeIntermediateField R R' →
    subringInProof_5 p a N (k1Impl p N : ℤ) R R' → submoduleInProof_3 a (arithmeticInProof_3 p a N : ℕ) q → submoduleInProof_3 a ((arithmeticInProof_3 p a N : ℤ) - (a + 1) * p) qs →
    submoduleInProof_3 a ((arithmeticInProof_3 p a N : ℤ) - 2 * p) cardLeIntermediateField →
    (rangeCast p a N q qs cardLeIntermediateField).IsWeightedHomogeneous (mvPolynomialEval a p) (arithmeticInProof_3 p a N) ∧
    mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) ^ p * rangeCast p a N q qs cardLeIntermediateField ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (arithmeticInProof_3 p a N + k1Impl p N), mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 →
      aevalIdentity_25 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aevalIdentity_25 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (LieCastCondition p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (rangeCast p a N q qs cardLeIntermediateField) ≠ 0

def PrimeCharPCondition_133 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (matrixMulVec : Derivation K B B) (g finsuppStrictBound w1Impl : B), g ≠ 0 → matrixMulVec finsuppStrictBound = g → matrixMulVec w1Impl = -(finsuppStrictBound ^ (p - 1) * g) →
  (∀ c u : B, matrixMulVec c = 0 → proj p matrixMulVec g finsuppStrictBound (c * u) = c * proj p matrixMulVec g finsuppStrictBound u) ∧
  (∀ u v : B, proj p matrixMulVec g finsuppStrictBound (u + v) = proj p matrixMulVec g finsuppStrictBound u + proj p matrixMulVec g finsuppStrictBound v) ∧
  (∀ u : B, proj p matrixMulVec g finsuppStrictBound u - g ^ (2 * p) * u ∈ Ideal.span {finsuppStrictBound}) ∧
  (∀ E : B, proj p matrixMulVec g finsuppStrictBound (finsuppStrictBound * E) ∈ Ideal.span {finsuppStrictBound ^ p, w1Impl} ∧ proj p matrixMulVec g finsuppStrictBound (w1Impl * E) ∈ Ideal.span {finsuppStrictBound ^ p, w1Impl})

def PrimeCharPCondition_134 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g finsuppStrictBound u : MatrixDetCondition K),
  g.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) eg → finsuppStrictBound.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) e →
  (proj p (derivationInProof_12 p K) g finsuppStrictBound u).IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) (e + 2 * p * eg)

def MvPolynomialIsWeightedHomogeneous_6 : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def MvPolynomialIsHomogeneousCondition_36 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def ArithmeticCondition_421 : Prop := MvPolynomialCondition_3 → MonicNatDegreeCondition_11 → IsAlgClosedPrimeCondition → IsAlgClosedPrimeCondition_3 → PrimeCharPCondition_25 → IsAlgClosedPrimeCondition_4 → IsAlgClosedPrimeCondition_2 → IsAlgClosedPrimeCondition_5 → PrimeCharPCondition_192 → PrimeIsAlgClosedCondition_10 → PrimeIsAlgClosedCondition_7 → PrimeCharPCondition_133 → PrimeCharPCondition_134 → MvPolynomialIsWeightedHomogeneous_6 → MvPolynomialIsHomogeneousCondition_36 → PrimeMvPolynomialCondition_2

theorem h0InProof_2 (h0 : MvPolynomialCondition_3) (h0Impl : MonicNatDegreeCondition_11) (h1 : IsAlgClosedPrimeCondition) (h2 : IsAlgClosedPrimeCondition_3) (h3 : PrimeCharPCondition_25) (h4 : IsAlgClosedPrimeCondition_4) (h5 : IsAlgClosedPrimeCondition_2) (h6Impl : IsAlgClosedPrimeCondition_5) (h7 : PrimeCharPCondition_192)
    (h8Impl : PrimeIsAlgClosedCondition_10) (h9Impl : PrimeIsAlgClosedCondition_7) (h10Impl : PrimeCharPCondition_133) (isWeightedHomogeneous_41 : PrimeCharPCondition_134) (h11Impl : MvPolynomialIsWeightedHomogeneous_6) (isWeightedHomogeneous_38 : MvPolynomialIsHomogeneousCondition_36) (h12 : ArithmeticCondition_421) : PrimeMvPolynomialCondition_2 :=
  h12 h0 h0Impl h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl isWeightedHomogeneous_41 h11Impl isWeightedHomogeneous_38

end Arithmetic.D
