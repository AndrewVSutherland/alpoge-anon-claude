module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.SiegelReduction.IdealMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def elimInProof_13 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (s • expInProof_4 M τ) (t • fun c => expInProof_2 M τ z c)

open Classical in
def matrixSiegel_3 (M : ℕ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      SiegelImpl p.1 ∧ x = elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (matrixElim M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def zeroLocusEval_2 (g M : ℕ) : Set (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) ∧
    (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
      eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def MatrixSiegelCondition_44 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), SiegelImpl τ₁ → SiegelImpl τ₂ →
      elimInProof_13 M τ₁ z₁ s₁ t₁ = elimInProof_13 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixElim M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixElim M τ₂ z₂ I

def ContinuousOnMatrixSiegelCondition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → CharZeroDerivationRankGermData g M,
      ContinuousOn (matrixSiegel_3 M I) (zeroLocusEval_2 g M)

def MatrixSiegelCondition_63 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), SiegelImpl τ →
      (∃ c, expInProof_2 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) d)
        (h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ),
        𝒢.EqnMonicCondition (idealMvPolynomial_10 g M) h ∧
        (∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M), eval x h ≠ 0 → x ∈ zeroLocusEval_2 g M) ∧
        eval (𝒢.imLmEqReLm (elimInProof_14 M τ z₀)) 𝒢.metricStrictBound ≠ 0

def IdealMvPolynomialCondition_38 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
        eval x B * w x = eval x A

def IdealMvPolynomialCondition_36 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ k * w x = eval x A'

def IdealMvPolynomialCondition_34 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.EqnMonicCondition P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 ∧ eval x B ≠ 0}

def IsPrimeCondition : Prop :=
  ∀ g M : ℕ, 0 < M → (idealMvPolynomial_10 g M).IsPrime

def ArithmeticAbelianHeightsCondition_124 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → PolynomialMvPolynomialCondition_10 g M) →
    MatrixSiegelCondition_44 → ContinuousOnMatrixSiegelCondition → MatrixSiegelCondition_63 →
    IdealMvPolynomialCondition_38 → IdealMvPolynomialCondition_36 → IsPrimeCondition → MatrixSiegelCondition_37 →
    MatrixSiegelCondition → IdealMvPolynomialCondition_34 → MatrixSiegelCondition_2 → MatrixSiegelCondition_166

end Arithmetic.AbelianHeights
