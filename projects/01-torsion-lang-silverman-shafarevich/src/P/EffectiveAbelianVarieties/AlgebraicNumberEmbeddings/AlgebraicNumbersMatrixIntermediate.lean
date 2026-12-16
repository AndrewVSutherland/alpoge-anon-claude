import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleCondition

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def mvPowerSeries_2 (Ω : Matrix n n ℂ) (L : AddSubgroup (ZmultiplesCarrier n)) (F : V n → ℂ) : Prop :=
  OpensDifferentiableAtToMulData Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ algebraicIndependentEqZero 1 (existsEncArr b) F = ε • F

structure AlgebraicNumbersAddMonoidEndData {M : snocLast} (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers) (Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)) :
    Prop where
  matrixInProof_21 : ∀ r, 2 ≤ r → EvenSubmoduleCardZmultiplesData r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_5 E θ g.1 N U ∧ ∀ a : ZmultiplesCarrier n, N • a ∈ submoduleInProof_19 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  existsMvPolynomialTotalDegree : ∃ m, ∀ g : DualCondition M, PrimeAlgebraicNumbersCondition_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  ofRealIdentity : ∀ e : AlgebraicNumbers →+* ℂ, ∃ Ω F, subringMvPolynomial Ω ∧ mvPowerSeries_2 Ω (submoduleInProof_19 n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n,
    (∀ l ∈ submoduleInProof_19 n, U l ∈ submoduleInProof_19 n) ∧ ∀ a, N • a ∈ submoduleInProof_19 n → e (θ a) = F (existsEncArr (U a)) ∧
      ∀ b, N • b ∈ submoduleInProof_19 n → e (E (subIsSymm a b)) = ex (subIsSymm (U a) (U b))

structure AlgebraicNumbersMatrixIntermediate (e : AlgebraicNumbers →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers) : Prop where
  sg : subringMvPolynomial Ω
  ex : ∀ t, e (E t) = ex t
  polynomialMvPolynomial : ∀ a, intermediateFieldInProof Ω (existsEncArr a) = c * e (θ a)

end subgroupInProof_3
