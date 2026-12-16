module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def expInProof_26 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def frameInProof_23 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ :=
  Sum.elim (expInProof M τ) (genFinsuppMembership M τ)

def frameInProof_22 (g M : ℕ) : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => arithmeticAbelianHeights_2 g)

def MatrixSiegelCondition_155 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def MatrixSiegelCondition_158 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∀ α β : Fin g → ℝ,
    expInProof_26 τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def MatrixSiegelCondition_94 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, expInProof_26 (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * expInProof_26 τ β (-α)

def MatrixSiegelCondition_81 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, expInProof_26 (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        expInProof_26 τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def MatrixSiegelCondition_93 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      expInProof_26 (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        expInProof_26 τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def MatrixExpCondition_2 : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      expInProof_26 τ (α + fun j => (k j : ℝ)) β = expInProof_26 τ α β ∧
        expInProof_26 τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * expInProof_26 τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), expInProof_26 τ (-α) (-β) = expInProof_26 τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M),
      expInProof M τ c =
        expInProof_26 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def SubgroupClosureCondition : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def SymplecticGroupMatrixCondition_3 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
          ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)

def SymplecticGroupMatrixCondition : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
          (∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)) ∧
          ∀ f : Frame g M, genFinsuppMembership M (matrixInProof_70 γ τ) f =
            h ^ arithmeticAbelianHeights_2 g * (∏ s, ζ (f s)) * genFinsuppMembership M τ (fun s => σ (f s))

def MatrixIsSymmCondition_10 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        SiegelImpl (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : CharZeroDerivationRankGermData g M,
          expInProof M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * expInProof M τ c

def MatrixIsSymmCondition_11 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        SiegelImpl (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : CharZeroDerivationRankGermData g M,
            expInProof M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * expInProof M τ c) ∧
          ∀ f : Frame g M, genFinsuppMembership M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f

def MvPolynomialFrameCondition_3 : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
    (∀ τ, SiegelImpl τ → aeval (frameInProof_23 M τ) G = 0) →
      ∀ m τ, SiegelImpl τ →
        aeval (frameInProof_23 M τ) (weightedHomogeneousComponent (frameInProof_22 g M) m G) = 0

def MatrixSiegelCondition_125 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ c : CharZeroDerivationRankGermData g M, expInProof M τ c ≠ 0

def MatrixSiegelCondition_118 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ f : Frame g M,
      ∃ c : CharZeroDerivationRankGermData g M, ‖genFinsuppMembership M τ f‖ ≤ K * ‖expInProof M τ c‖ ^ arithmeticAbelianHeights_2 g

def ArithmeticAbelianHeightsCondition_226 : Prop := MatrixSiegelCondition_155 → MatrixSiegelCondition_158 → MatrixSiegelCondition_94

def ArithmeticAbelianHeightsCondition_303 : Prop :=
  MatrixSiegelCondition_94 → MatrixSiegelCondition_81 → MatrixSiegelCondition_93 → MatrixExpCondition_2 →
    SubgroupClosureCondition → MatrixSymplecticGroupCondition → SymplecticGroupMatrixCondition_3

def ArithmeticAbelianHeightsCondition_271 : Prop :=
  SymplecticGroupMatrixCondition_3 → MvPolynomialEvalDualCondition → MatrixExpCondition → MatrixSymplecticGroupCondition →
    MatrixSiegelCondition_125 → SymplecticGroupMatrixCondition

def ArithmeticAbelianHeightsCondition_285 : Prop :=
  MatrixSiegelCondition_94 → MatrixSiegelCondition_81 → MatrixExpCondition_2 → MatrixIsSymmCondition_10

def ArithmeticAbelianHeightsCondition_388 : Prop :=
  MatrixIsSymmCondition_10 → MvPolynomialEvalDualCondition → MatrixExpCondition → MatrixSiegelCondition_125 →
    MatrixIsSymmCondition_11

def ArithmeticAbelianHeightsCondition_252 : Prop := MatrixIsSymmCondition_11 → MvPolynomialFrameCondition_3

def ArithmeticAbelianHeightsCondition_253 : Prop :=
  SymplecticGroupMatrixCondition → MatrixSymplecticGroupCondition → MatrixSiegelCondition_8 → MatrixMvPolynomialCondition_12 →
    MatrixExpCondition → MatrixSiegelCondition_118

end Arithmetic.AbelianHeights
