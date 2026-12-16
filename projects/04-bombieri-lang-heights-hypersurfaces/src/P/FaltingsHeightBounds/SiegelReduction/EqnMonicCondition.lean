module
public import P.ThetaIntegralModels.ThetaConstants.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def expInProof_32 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def eqnInProof (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def DifferentiableExpCondition_4 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + eqnInProof m) = f z ∧
      f (z + τ *ᵥ eqnInProof m) =
        exp (-(Real.pi * I * a * (eqnInProof m ⬝ᵥ τ *ᵥ eqnInProof m)) -
          2 * Real.pi * I * a * (eqnInProof m ⬝ᵥ z)) * f z

def submoduleInProof_142 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, DifferentiableExpCondition_4 a τ f ∧ DifferentiableExpCondition_4 b τ h ∧ F = f * h}

def expInProof_47 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def matrixInProof_98 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def matrixInProof_79 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def matrixInProof_70 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  matrixInProof_98 γ τ * (matrixInProof_79 γ τ)⁻¹

def MinCondition (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def matrixInProof_77 (τ : Matrix (Fin g) (Fin g) ℂ) (t : arithmeticAbelianHeights g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • matrixInProof_67 p

def expInProof_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : CharZeroDerivationRankGermData g M → ℂ :=
  fun c => expInProof M τ c

def matrixSiegel_2 (g M : ℕ) : Set (CharZeroDerivationRankGermData g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ ∧ ∃ s : ℂ, x = s • expInProof_4 M τ}

def idealMvPolynomial_17 (g M : ℕ) : Ideal (MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :=
  vanishingIdeal ℂ (matrixSiegel_2 g M)

def EqnCondition_4 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def eqnInProof_2 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def BijOnCondition (M : ℕ) (T : Finset (CharZeroDerivationRankGermData g M)) : Prop :=
  (∀ c ∈ T, EqnCondition_4 M c) ∧
    Set.BijOn (eqnInProof_2 M) (T : Set (CharZeroDerivationRankGermData g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def mvPolynomialInProof_24 {M : ℕ} (T : Finset (CharZeroDerivationRankGermData g M)) : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ :=
  ∏ c ∈ T, X c

def mvPolynomialInProof_21 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure CoordMvPolynomialSepEqnData (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  metricStrictBound : MvPolynomial (Fin d) ℂ
  polynomialMvPolynomial_4 : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace CoordMvPolynomialSepEqnData

variable {ι : Type} {d : ℕ} (𝒢 : CoordMvPolynomialSepEqnData ι d)

def imLmEqReLm (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def EqnMonicCondition (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.metricStrictBound ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 E (𝒢.imLmEqReLm x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 𝒢.eqn (𝒢.imLmEqReLm x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound * x i = mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.metricStrictBound ≠ 0 → mvPolynomialInProof_21 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.imLmEqReLm x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.metricStrictBound ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end CoordMvPolynomialSepEqnData

end Arithmetic.AbelianHeights
