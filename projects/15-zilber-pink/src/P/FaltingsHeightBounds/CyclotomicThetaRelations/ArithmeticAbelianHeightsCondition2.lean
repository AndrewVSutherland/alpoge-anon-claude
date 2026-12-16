module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev ArithmeticAbelianHeightsCarrier (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) : Type :=
  Σ x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M, Fin (m x)

def elimInProof_41 {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (s : ArithmeticAbelianHeightsCarrier m) : CharZeroDerivationRankGermData g M :=
  Sum.elim id id s.1

def elimInProof_44 {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((elimInProof_41 s).1 j : ℕ) : ℚ) / M

def matrixInProof_267 {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => elimInProof_44 n s j * elimInProof_44 n s k

def isRightElim {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then elimInProof_44 n s else 0

def expElim {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, elimInProof_44 n s j * (((elimInProof_41 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixExpElim (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ // matrixInProof_267 n = A ∧ isRightElim n = v},
    expElim n.1

def supportCoeff_8 (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * matrixExpElim m A v

def expInProof_31 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def elimInProof_34 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (expInProof M τ) fun c => expInProof_2 M τ z c

def inlInProof_30 (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def inrInProof_12 (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def mvPolynomialInProof_166 (d e : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => inlInProof_30 m = d ∧ inrInProof_12 m = e),
    monomial m (P.coeff m)

def MvPolynomialMatrixCondition_9 (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ,
    P ∈ idealMvPolynomial_10 g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      SiegelImpl τ → eval (elimInProof_34 M τ z) (mvPolynomialInProof_166 d e P) = 0

def MatrixMatrixCondition_9 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ | matrixInProof_267 n = A}

def MatrixSiegelCondition_107 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), SiegelImpl τ →
    Summable (fun n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ =>
        ‖expElim n * expInProof_31 (matrixInProof_267 n) (isRightElim n) τ z‖) ∧
      HasSum (fun n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ =>
          expElim n * expInProof_31 (matrixInProof_267 n) (isRightElim n) τ z)
        (eval (elimInProof_34 M τ z) (monomial m 1))

def MvPolynomialMatrixCondition_8 (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), SiegelImpl τ →
    Summable (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖supportCoeff_8 P AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z‖) ∧
      HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          supportCoeff_8 P AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z)
        (eval (elimInProof_34 M τ z) P)

def ArithmeticAbelianHeightsCondition_150 : Prop :=
  ∀ g M : ℕ, MatrixMatrixCondition_9 g M → MatrixSiegelCondition_107 g M → MvPolynomialMatrixCondition_8 g M

def SummableHasSumCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def MatrixIsSymmCondition_3 (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ AlgebraicNumbersAddMonoidEndData, c AlgebraicNumbersAddMonoidEndData ≠ 0 → AlgebraicNumbersAddMonoidEndData.1.IsSymm ∧ (∀ j k, ((D : ℚ) * AlgebraicNumbersAddMonoidEndData.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * AlgebraicNumbersAddMonoidEndData.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), SiegelImpl τ →
      Summable (fun AlgebraicNumbersAddMonoidEndData => ‖c AlgebraicNumbersAddMonoidEndData * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z‖) ∧
        HasSum (fun AlgebraicNumbersAddMonoidEndData => c AlgebraicNumbersAddMonoidEndData * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z) 0) →
    c = 0

def ArithmeticAbelianHeightsCondition_167 : Prop :=
  SummableHasSumCondition_2 → ∀ g : ℕ, MatrixIsSymmCondition_3 g

def SubfieldSubmoduleCondition_2 : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def MatrixSubfieldCondition_2 (g M : ℕ) : Prop :=
  MatrixMatrixCondition_9 g M → 0 < M →
    ∀ (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), matrixExpElim m A v ∈ subfieldInProof_15 M ∧
      (matrixExpElim m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def CoprimeExpCondition_2 (g M : ℕ) (hM : 0 < M) : Prop :=
  MatrixMatrixCondition_9 g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (matrixExpElim m A v) =
        (∏ x ∈ m.support, Sum.elim (expInProof_14 M k) (expInProof_14 M k) x ^ m x) *
          matrixExpElim (m.mapDomain (Sum.map σ σ)) A v

def CoprimeExpCondition_4 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (expInProof_17 M 1) = expInProof_17 M k →
    ∀ σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M, (∀ c, σ c = modLt hM k c) →
    ∀ (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      supportCoeff_8 (mvPolynomialInProof_207 σ (expInProof_14 M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (supportCoeff_8 P A v)

def ArithmeticAbelianHeightsCondition_169 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), MatrixMatrixCondition_9 g M → CoprimeExpCondition_2 g M hM →
    CoprimeExpCondition_4 g M hM

def MvPolynomialMvPolynomialCondition_8 (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (d e : ℕ),
    mvPolynomialInProof_166 d e (mvPolynomialInProof_207 σ ε (P.map (φ : ℂ →+* ℂ))) =
      mvPolynomialInProof_207 σ ε ((mvPolynomialInProof_166 d e P).map (φ : ℂ →+* ℂ))

def ArithmeticAbelianHeightsCondition_141 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), MvPolynomialMatrixCondition_9 g M → MatrixMatrixCondition_9 g M →
    MvPolynomialMatrixCondition_8 g M → MatrixIsSymmCondition_3 g → MatrixSubfieldCondition_2 g M →
    CoprimeExpCondition_4 g M hM → MvPolynomialMvPolynomialCondition_8 g M → CoprimeMvPolynomialCondition_3 g M hM

def ArithmeticAbelianHeightsCondition_201 : Prop :=
  ∀ g M : ℕ, MvPolynomialMatrixCondition_9 g M → MatrixMatrixCondition_9 g M →
    MvPolynomialMatrixCondition_8 g M → MatrixIsSymmCondition_3 g → MatrixSubfieldCondition_2 g M →
    SubfieldSubmoduleCondition_2 → SubmoduleSpanCondition_29 g M

end Arithmetic.AbelianHeights
