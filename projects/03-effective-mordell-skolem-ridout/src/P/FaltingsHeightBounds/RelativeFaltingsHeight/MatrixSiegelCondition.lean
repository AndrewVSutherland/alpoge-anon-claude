module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def expInProof_52 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (z : Fin g → ℂ) :
    CharZeroDerivationRankGermData g M → ℂ :=
  fun c => ε c * expInProof_2 M τ z (σ c)

def RingHomKerCondition_2 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) : Prop :=
  ∀ p : CharZeroDerivationRankGermData g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • expInProof_52 M τ σ ε z

def MvPolynomialIsHomogeneousCondition_38 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) : Prop :=
  (∀ c, expInProof_10 hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (CharZeroDerivationRankGermData g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : intermediateFieldInProof_4 hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : intermediateFieldInProof_4 hM ρ) : F) = ρ (X (arithmeticAbelianHeights_5 hM)) ^ d / ρ B

def MatrixSiegelCondition_115 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), SiegelImpl τ →
    MeasurableSet (icoMatrix τ r) ∧ volume (icoMatrix τ r) < ⊤

def MatrixSiegelCondition_70 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → SiegelImpl τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + matrixMulVec_2 τ M p q ∈ icoMatrix τ M

def MatrixSiegelCondition_68 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), 0 < M → SiegelImpl τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ expInProof_52 M τ σ ε (u + matrixMulVec_2 τ M p q) =
      e • expInProof_52 M τ σ ε u

def IsOpenMeasurableSetCondition : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def MatrixMvPolynomialCondition_21 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      (∀ z, eval (fun c => expInProof_2 M τ z c) P = 0) ↔
        ∀ z, eval (expInProof_52 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    idealMvPolynomial_3 L i τ M = idealMvPolynomial_7 L s τ' M σ ε ∧
      ∀ (y : CharZeroDerivationRankGermData g M → L) (infinitePlaceInProof κ₁ : ℂ), expInProof M τ = infinitePlaceInProof • (i ∘ y) →
        (fun c => ε c * expInProof M τ' (σ c)) = κ₁ • (φ ∘ expInProof M τ) →
        (fun c => ε c * expInProof M τ' (σ c)) = (κ₁ * φ infinitePlaceInProof) • (s ∘ y)

def MatrixMvPolynomialCondition_22 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    IdealMvPolynomialCondition_10 L i τ M →
    (∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      (∀ z, eval (fun c => expInProof_2 M τ z c) P = 0) ↔
        ∀ z, eval (expInProof_52 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : CharZeroDerivationRankGermData g M → ℂ, p ≠ 0 →
      (∀ P ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * expInProof_2 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
      RingHomKerCondition L i τ M F ρ → RingHomKerCondition_2 ρ s τ' σ ε

def MatrixDetCondition_18 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (v : CharZeroDerivationRankGermData g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖expInProof M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * expInProof M τ (σ c)) = κ • v → κ ≠ 0

def MvPolynomialTopFormModelCondition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 →
    ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
      ∃ m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : intermediateFieldInProof_4 hM ρ) = m'.coord j) ∧
        (m.coeff : intermediateFieldInProof_4 hM ρ) = m'.coeff ∧ MvPolynomialIsHomogeneousCondition_38 hM m'

def MvPolynomialMatrixCondition_18 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g),
    SiegelImpl τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    RingHomKerCondition_2 ρ s τ σ ε → MvPolynomialIsHomogeneousCondition_38 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvPolynomialCoeff hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ icoMatrix τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def ArithmeticAbelianHeightsCondition_189 : Prop :=
  MatrixSiegelCondition_70 → MatrixSiegelCondition_68 → MvPolynomialMatrixCondition_18

def MvPolynomialMatrixCondition_15 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (c : ℂ),
    SiegelImpl τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    RingHomKerCondition_2 ρ s τ σ ε → MvPolynomialIsHomogeneousCondition_38 hM m →
    (∀ᵐ z, mvPolynomialCoeff hM m s τ σ ε z = c) →
    m.eNNReal s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (icoMatrix τ M)

def ArithmeticAbelianHeightsCondition_171 : Prop :=
  MatrixSiegelCondition_115 → IsOpenMeasurableSetCondition → MvPolynomialMatrixCondition_18 → MvPolynomialMatrixCondition_15

def MvPolynomialTopFormModelCondition_2 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F), ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 →
    ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) 0, m.Regular

def MatrixSiegelCondition_72 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular

def MatrixSiegelCondition_38 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          m.Regular ∧ ∃ h : ℝ, m.eReal = (h : EReal)

end Arithmetic.AbelianHeights
