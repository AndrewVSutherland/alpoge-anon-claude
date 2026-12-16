module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField MeasureTheory

def MatrixSiegelCondition_123 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ), SiegelImpl τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → intermediateFieldInProof_4 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 s τ' σ ε ρ ((r j : intermediateFieldInProof_4 hM ρ) : F) z = 0) →
              ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def MatrixSiegelCondition_14 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → IdealMvPolynomialCondition_10 L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ))

def ArithmeticAbelianHeightsCondition_129 : Prop :=
  MatrixSiegelCondition → AnalyticOnNhdUnivCondition →
    ∀ (g M : ℕ) (hM : 0 < M), MatrixSiegelCondition_123 g M hM → MatrixSiegelCondition_14 g M hM →
      MatrixSiegelCondition_10 g M hM

def MatrixSiegelCondition_46 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M)

def ArithmeticAbelianHeightsCondition_17 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → MatrixSiegelCondition_46 g M

def MatrixSiegelCondition_25 : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → SiegelImpl τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (expInProof_9 N τ z) G}) ≤ (k * N ^ 2) ^ g

def MatrixSiegelCondition_19 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), SiegelImpl τ →
      (idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def ArithmeticAbelianHeightsCondition_186 : Prop :=
  MatrixSiegelCondition → MatrixSiegelCondition_19

def MatrixSiegelCondition_24 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → SiegelImpl τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def ArithmeticAbelianHeightsCondition_204 : Prop :=
  MatrixSiegelCondition → MatrixIsSymmCondition → MatrixSiegelCondition_7 → MatrixSiegelCondition_25 →
    MatrixSiegelCondition_24

def NumberFieldIdealCondition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def IdealMvPolynomialCondition_29 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def ArithmeticAbelianHeightsCondition_176 : Prop :=
  MatrixSiegelCondition_19 → ∀ (g M : ℕ) (hM : 0 < M), MatrixSiegelCondition_14 g M hM

def ArithmeticAbelianHeightsCondition_184 : Prop :=
  MatrixSiegelCondition → AnalyticOnNhdUnivCondition → MatrixSiegelCondition_19 → MatrixSiegelCondition_24 →
    NumberFieldIdealCondition_13 → IdealMvPolynomialCondition_29 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      MatrixSiegelCondition_123 g M hM

def ArithmeticAbelianHeightsCondition_121 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), MatrixSiegelCondition_123 0 M hM

def ArithmeticAbelianHeightsCondition_154 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_123 g M hM) →
    ArithmeticAbelianHeightsCondition_17 → MatrixSiegelCondition_31

end Arithmetic.AbelianHeights
