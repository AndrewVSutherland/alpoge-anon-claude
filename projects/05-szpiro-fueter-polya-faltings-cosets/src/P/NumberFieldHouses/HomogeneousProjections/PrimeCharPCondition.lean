import P.NumberFieldHouses.HomogeneousProjections.Lift

noncomputable section
namespace Arithmetic.D
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def arithmeticInProof_107 : Fin 3 → Fin 5 := ![0, 1, 2]

def isTranscendenceBasisEqTrdeg (l : Fin 5) (j : Fin 2) : elimInr notAlgebraicIndependent := ⟨(l, (j : ℕ)), j.isLt⟩

def mvPolynomialRename_2 (K : Type) [CommRing K] : MatrixDetCondition K →ₐ[K] idealMvPowerSeries K notAlgebraicIndependent := MvPolynomial.rename fun v => isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2

def coeffInProof_7 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (arithmeticInProof_107 v.1)).coeff v.2

def wittVector_46 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p notAlgebraicIndependent K) (matrixZMod G m0 q)

def mvPolynomialEval_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    MatrixDetCondition K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 G)).coeff i

def PrimeMvPolynomialCondition_42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    MvPolynomialMonicMonicWittVectorData a N G →
    (mvPolynomialInProof_175 G).IsWeightedHomogeneous (submoduleExpSym a) (a * N) ∧
    MvPolynomial.map isReducedIdeal (mvPolynomialInProof_175 G) = mvPolynomialInProof_175 (G.map (MvPolynomial.map isReducedIdeal)) ∧
    (∀ i < 2, mvPolynomialRename_2 K (mvPolynomialEval_5 p K G i) = (wittVector_46 p K G m0 0).coeff i) ∧
    (wittVector_46 p K G m0 1).coeff 0 = MvPolynomial.C (isReducedIdeal m0) -
      (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) ∧
    (∀ P : MatrixDetCondition K, ev K notAlgebraicIndependent ζ (mvPolynomialRename_2 K P) = MvPolynomial.eval (coeffInProof_7 ζ) P) ∧
    (MvPolynomial.eval ζ (matrixZMod G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (coeffInProof_7 ζ) (mvPolynomialEval_5 p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : MatrixDetCondition K), P.IsWeightedHomogeneous (mvPolynomialEval a p) e →
      mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K (wt a) ((e : ℝ) / p) ∧ mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K 1 ((e : ℝ) / p)) ∧
    grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) = mvPolynomialRename_2 K (MvPolynomial.X (0, 0)) ^ p

def PrimeCharPCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N EvalBallCondition C0 → (mvPolynomialInProof_175 EvalBallCondition).IsWeightedHomogeneous (submoduleExpSym a) (a * N) →
    MonicMonicDegDerivativeData p a N (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) b (mvPolynomialAeval_18 C0)
      (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) →
    (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))).IsHomogeneous
      (a * N * (N - 1)) →
    derivationInProof_12 p K (mvPolynomialEval_5 p K EvalBallCondition 1) = -(mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) ^ (p - 1) *
      derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) ∧
    (derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))).IsWeightedHomogeneous (mvPolynomialEval a p) (a * (N - 1)) ∧
    (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))).IsWeightedHomogeneous (mvPolynomialEval a p) (a * N) ∧
    (mvPolynomialEval_5 p K EvalBallCondition 1).IsWeightedHomogeneous (mvPolynomialEval a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 →
      aevalIdentity_25 (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) ≠ 0)

def PrimeCharPCondition_117 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (finsuppStrictBound w1Impl Q : MatrixDetCondition K) (Δ : MvPolynomial (Fin 2) K), PrimeCharPCondition_133 → PrimeCharPCondition_134 → MvPolynomialIsWeightedHomogeneous_6 → 1 ≤ a → 1 ≤ N →
    derivationInProof_12 p K finsuppStrictBound ≠ 0 → derivationInProof_12 p K w1Impl = -(finsuppStrictBound ^ (p - 1) * derivationInProof_12 p K finsuppStrictBound) →
    (derivationInProof_12 p K finsuppStrictBound).IsWeightedHomogeneous (mvPolynomialEval a p) (a * (N - 1)) → finsuppStrictBound.IsWeightedHomogeneous (mvPolynomialEval a p) (a * N) →
    w1Impl.IsWeightedHomogeneous (mvPolynomialEval a p) (p * (a * N)) → Q.IsWeightedHomogeneous (mvPolynomialEval a p) (arithmeticInProof_3 p a N) →
    Δ.IsHomogeneous δ →
    mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (arithmeticInProof_3 p a N + k1Impl p N), finsuppStrictBound, w1Impl} →
    ∃ P A subalgebraInProof_4 E1Impl : MatrixDetCondition K, P.IsWeightedHomogeneous (mvPolynomialEval a p) (p * algebraMapNeZero a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ finsuppStrictBound = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationInProof_12 p K finsuppStrictBound) ^ (2 * p) * MvPolynomial.eval ξ Q ^ submoduleInProof_26 a N) ∧
      mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * submoduleInProof_26 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (algebraMapNeZero a N + 1)) + subalgebraInProof_4 * finsuppStrictBound ^ p + E1Impl * w1Impl ∧
      A.IsWeightedHomogeneous (mvPolynomialEval a p) (p * (submoduleInProof_26 a N * δ + algebraMapNeZero a N) - p * (algebraMapNeZero a N + 1)) ∧
      subalgebraInProof_4.IsWeightedHomogeneous (mvPolynomialEval a p) (p * (submoduleInProof_26 a N * δ + algebraMapNeZero a N) - p * (a * N)) ∧
      E1Impl.IsWeightedHomogeneous (mvPolynomialEval a p) (p * (submoduleInProof_26 a N * δ + algebraMapNeZero a N) - p * (a * N))

def PrimeCharPCondition_146 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A subalgebraInProof_4 E1Impl : idealMvPowerSeries K notAlgebraicIndependent)
    (δ T n c k : ℕ), MvPolynomialIsHomogeneousCondition_36 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ submoduleDep p notAlgebraicIndependent K 1 n → A ∈ submoduleDep p notAlgebraicIndependent K 1 c → subalgebraInProof_4 ∈ submoduleDep p notAlgebraicIndependent K 1 c → E1Impl ∈ submoduleDep p notAlgebraicIndependent K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0), MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)] Δ ^ (p * T) * P =
      A * grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) ^ (n + 1) + subalgebraInProof_4 * (r 0).coeff 0 ^ p + E1Impl * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k r) * submoduleDep p notAlgebraicIndependent K 1 k

end Arithmetic.D
