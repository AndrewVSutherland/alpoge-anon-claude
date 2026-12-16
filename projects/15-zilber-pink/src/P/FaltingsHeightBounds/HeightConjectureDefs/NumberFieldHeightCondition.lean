module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldTopFormModelCondition
public import P.FaltingsHeightBounds.HeightConjectureDefs.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.HeightConjectureDefs.AbelianVariety

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def icoMatrix (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def matrixMulVec_2 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def VolumeIcoMatrixCondition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ icoMatrix τ' M \ Z, ∀ z' ∈ icoMatrix τ' M \ Z,
    z ≠ z' → ∃ c, mvPolynomialInProof_34 s τ' σ ε ρ (ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) z ≠
      mvPolynomialInProof_34 s τ' σ ε ρ (ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) z'

def NumberFieldIntermediateField_4 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (y : CharZeroDerivationRankGermData g M → L)
    (m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (intermediateFieldInProof_4 hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (intermediateFieldInProof_4 hM ρ) K'] (b : CharZeroDerivationRankGermData g M)
    (a : Fin (g + 1) → CharZeroDerivationRankGermData g M → L') (β : K'),
    y b ≠ 0 → algebraMapIntermediateField hM ρ (a 0) ≠ (0 : K') → m₀.algebraMapCoeff L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (algebraMapIntermediateField hM ρ (a j.succ) / algebraMapIntermediateField hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.algebraMapCoeff L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) /
          algebraMapIntermediateField hM ρ (a 0))))
      ((N₁ : K') * β)

def LKCondition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (intermediateFieldInProof_4 hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (intermediateFieldInProof_4 hM ρ) K''] (a : Fin (g + 1) → CharZeroDerivationRankGermData g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (intermediateFieldInProof_4 hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      algebraMapIntermediateField hM ρ (a j.succ) / algebraMapIntermediateField hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (algebraMapIntermediateField hM ρ (a j.succ) / algebraMapIntermediateField hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (algebraMapIntermediateField hM ρ (a j.succ) / algebraMapIntermediateField hM ρ (a 0) : K''))) K'' ≤ δ

def TopFormModelIntermediateField {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (y : CharZeroDerivationRankGermData g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, NumberFieldIntermediateField_4 hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
      (ε : CharZeroDerivationRankGermData g M → ℂ) (κ : ℂ), SiegelImpl τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε ∧
      (fun c => ε c * expInProof M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, mvPolynomialCoeff hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def MatrixSiegelCondition_86 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IdealMvPolynomialCondition_10 L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (CharZeroDerivationRankGermData g M) L₁ →ₐ[L₁] F₁), RingHomKerCondition L₁ i₁ τ M F₁ ρ₁ →
            TopFormModelIntermediateField hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def MatrixSiegelCondition_60 (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    b₀ ≤ (⨆ c, ‖expInProof M τ c‖) ^ 4 * (τ.map Complex.im).det

def MatrixSiegelCondition_10 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
          ∀ k : intermediateFieldInProof_4 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvPolynomialInProof_34 s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ))

def MatrixSiegelCondition_56 (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → LKCondition hM ρ δ

def MatrixSiegelCondition_33 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε → VolumeIcoMatrixCondition hM ρ s τ' σ ε

def ArithmeticAbelianHeightsCondition_22 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ MatrixSiegelCondition_86 g M hM N₁ ∧
      MatrixSiegelCondition_60 g M b₀ ∧ MatrixSiegelCondition_10 g M hM ∧
      MatrixSiegelCondition_56 g M hM δ ∧ MatrixSiegelCondition_33 g M hM

def MvPolynomialMatrixCondition_5 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, mvPolynomialInProof_34 s τ' σ ε ρ (algebraMap L F a) z = s a

def NumberFieldMvPolynomialCondition_76 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (e : intermediateFieldInProof_4 hM ρ),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    TopFormModel.natDegreeIdentity m = e • TopFormModel.natDegreeIdentity m' →
    ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z =
      mvPolynomialInProof_34 s τ' σ ε ρ (e : F) z * mvPolynomialCoeff hM m' s τ' σ ε z

def NumberFieldMvPolynomialCondition_74 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (c : ℂ),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    VolumeIcoMatrixCondition hM ρ s τ' σ ε → (∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.eNNReal s

def NumberFieldMvPolynomialCondition_63 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    VolumeIcoMatrixCondition hM ρ s τ' σ ε → m.Regular → ∃ c : ℂ, ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = c

def DifferentiableIsCompactCondition : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def NumberFieldMvPolynomialCondition_77 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    VolumeIcoMatrixCondition hM ρ s τ' σ ε → m.Regular →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + matrixMulVec_2 τ' M p q) * Q z =
        P z * Q (z + matrixMulVec_2 τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def ArithmeticAbelianHeightsCondition_79 : Prop :=
  DifferentiableIsCompactCondition → NumberFieldMvPolynomialCondition_77 → NumberFieldMvPolynomialCondition_63

def NumberFieldMvPolynomialCondition_122 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ)
    (m m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (c₀ : ℂ),
    SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ' M σ ε →
    VolumeIcoMatrixCondition hM ρ s τ' σ ε →
    (∀ k : intermediateFieldInProof_4 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvPolynomialInProof_34 s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, mvPolynomialCoeff hM m₀ s τ' σ ε z = c₀) → m.Regular →
    ∃ a : L, a ≠ 0 ∧ TopFormModel.natDegreeIdentity m = algebraMap L (intermediateFieldInProof_4 hM ρ) a • TopFormModel.natDegreeIdentity m₀

def ArithmeticAbelianHeightsCondition_83 : Prop :=
  NumberFieldMvPolynomialCondition_76 → NumberFieldMvPolynomialCondition_63 → NumberFieldMvPolynomialCondition_122

def MatrixENNRealCondition : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (y : CharZeroDerivationRankGermData g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * expInProof M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖expInProof M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def NumberFieldTopFormModelCondition_4 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : TopFormModel L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    TopFormModel.natDegreeIdentity m = algebraMap L K a • TopFormModel.natDegreeIdentity m₀ →
    m.algebraMapCoeff L' K' = algebraMap L K' a • m₀.algebraMapCoeff L' K'

def NumberFieldMvPolynomialCondition_88 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CharZeroDerivationRankGermData g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → NumberFieldIntermediateField_4 hM ρ y m₀ N₁ →
    LKCondition hM ρ δ →
    TopFormModel.natDegreeIdentity m = algebraMap L (intermediateFieldInProof_4 hM ρ) a • TopFormModel.natDegreeIdentity m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediateFieldInProof_4 hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (intermediateFieldInProof_4 hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (intermediateFieldInProof_4 hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (intermediateFieldInProof_4 hM ρ) K')) = ⊤ →
      IsAbovePlace w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.inLogLatticeAlgebraMap w w' O).Nonempty ∧ ∀ t ∈ m.inLogLatticeAlgebraMap w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def MatrixSiegelCondition_119 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → TopFormModelIntermediateField hM ρ y N₁ →
        ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.eReal_2 w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s)

def ArithmeticAbelianHeightsCondition_85 : Prop :=
  NumberFieldHeightOneSpectrum_9 → NumberFieldHeightOneSpectrum_10 → NumberFieldHeightOneSpectrum_17 → NumberFieldTopFormModelCondition_3 → NumberFieldTopFormModelCondition_4 →
    NumberFieldMvPolynomialCondition_88

def MatrixNumberFieldCondition_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
    SiegelImpl τ → i₁.comp (algebraMap L L₁) = i → RingHomKerCondition L i τ M F ρ →
    IdealMvPolynomialCondition_10 L i τ M →
    (∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (CharZeroDerivationRankGermData g M) L₁ →ₐ[L₁] F₁)
      (φ : intermediateFieldInProof_4 hM ρ →+* intermediateFieldInProof_4 hM ρ₁),
      RingHomKerCondition L₁ i₁ τ M F₁ ρ₁ ∧ IdealMvPolynomialCondition_10 L₁ i₁ τ M ∧
        IsCompositum (algebraMap L L₁) (algebraMap L (intermediateFieldInProof_4 hM ρ))
          (algebraMap L₁ (intermediateFieldInProof_4 hM ρ₁)) φ

def NumberFieldHeightCondition_3 : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end Arithmetic.AbelianHeights
