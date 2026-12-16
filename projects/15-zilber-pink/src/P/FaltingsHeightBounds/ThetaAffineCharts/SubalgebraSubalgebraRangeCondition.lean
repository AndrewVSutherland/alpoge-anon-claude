module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.TopFormNormBounds.ERealCoeLeCoeIff
public import P.FaltingsHeightBounds.HeightBaseChange.HstrictHdropHyp
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open NumberField IsDedekindDomain Height Module

def ArithmeticAbelianHeightsCondition_34 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ MatrixSiegelCondition_86 g M hM (N g M)

def ArithmeticAbelianHeightsCondition_43 (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ MatrixSiegelCondition_86 g M hM (N g M) ∧
      MatrixSiegelCondition_60 g M (b g M) ∧ MatrixSiegelCondition_10 g M hM ∧
      MatrixSiegelCondition_56 g M hM (δ g M) ∧ MatrixSiegelCondition_33 g M hM

def logFactorial_2 (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def MatrixSiegelCondition_167 (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : CharZeroDerivationRankGermData g M → K),
      finrank ℚ K = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → IdealMvPolynomialCondition_10 K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) K →ₐ[K] F),
        RingHomKerCondition K i τ M F ρ → ∀ m : TopFormModel K (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.eReal ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def logFactorial (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def NumberFieldIsGaloisCondition_51 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def IntermediateFieldAlgebraicClosure_23 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → SiegelImpl Ω → A.ToOverOpensCondition_2 σ Ω →
      (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : CharZeroDerivationRankGermData A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        ArithmeticAbelianHeightsCondition i (expInProof M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.AlgebraicClosureCondition_2 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def factorialInProof_49 (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def IntermediateFieldAlgebraicClosure_16 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    finrank ℚ K = d → A.dim = g → A.MatrixDimCondition_2 →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
    ∀ m : TopFormModel K A.functionField g, m.Regular →
      m.eReal ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def subalgebraRange (M₀ : ℕ → ℕ → ℕ) (naturalInProof_72 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (subalgebraInProof_5 : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |subalgebraInProof_5 (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (naturalInProof_72 g n (8 * M₀ g n) d' : ℝ)⌉₊

def LogFactorialCondition_5 : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), ArithmeticAbelianHeightsCondition_43 L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_14 g M hM) →
      MatrixSiegelCondition_167 (fun g => L g * R g) (logFactorial_2 N δ b)

def LogFactorialCondition : Prop := NumberFieldIsGaloisCondition_51 logFactorial

def FactorialCondition_4 : Prop := IntermediateFieldAlgebraicClosure_23 factorialInProof_49

def SubalgebraSubalgebraRangeCondition : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (naturalInProof_72 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (subalgebraInProof_5 : ℕ → ℕ → ℝ),
    MatrixSiegelCondition_100 M₀ naturalInProof_72 → IntermediateFieldAlgebraicClosure_23 D → IntermediateFieldAlgebraicClosure_4 →
      NumberFieldIsCompositumCondition_2 → NumberFieldIsGaloisCondition_51 subalgebraInProof_5 → AbelianVarietyFunctionFieldCondition →
        IntermediateFieldAlgebraicClosure_5 → IntermediateFieldAlgebraicClosure_16 (subalgebraRange M₀ naturalInProof_72 D subalgebraInProof_5)

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
