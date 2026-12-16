module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def exteriorPowerMulti (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def matrixElim_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M) : ℂ :=
  matrixElim M τ z I / ((2 * Real.pi * Complex.I) ^ g * expInProof M τ b ^ 2)

def elimInProof_80 (g M : ℕ) : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def MvPolynomialIsWeightedHomogeneous_4 (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (b : CharZeroDerivationRankGermData g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (elimInProof_80 g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → expInProof M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * matrixElim_4 M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => expInProof M τ c / expInProof M τ b)
            (fun c => expInProof_2 M τ z c)) (d j) *
            (N₁ * matrixElim_4 M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def ArithmeticAbelianHeightsCondition_345 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    MvPolynomialIsWeightedHomogeneous_4 g M N₁

def ExteriorPowerMultiCondition_2 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        exteriorPowerMulti L' f

def AlgebraMapCondition_23 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    exteriorPowerMulti L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        exteriorPowerMulti L' (fun j => r (e j))

def NumberFieldTopFormModelCondition_20 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.algebraMapCoeff L K

def NumberFieldTopFormModelCondition_15 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    exteriorPowerMulti L f = e • m.algebraMapCoeff L K →
      exteriorPowerMulti L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.algebraMapCoeff L' K'

def NumberFieldMatrixCondition_36 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), SiegelImpl τ → RingHomKerCondition L i τ M F ρ →
    ∀ k : intermediateFieldInProof_4 hM ρ,
      (∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def NumberFieldMatrixCondition_31 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), SiegelImpl τ → RingHomKerCondition L i τ M F ρ →
    (∀ c, ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (expInProof_10 hM ρ c : F) z =
      expInProof_2 M τ z c / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → intermediateFieldInProof_4 hM ρ),
      ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : intermediateFieldInProof_4 hM ρ) : F)
        z = eval₂ i (fun j => mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def MatrixSiegelCondition_135 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) (κ : ℂ),
      expInProof M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          (∀ᵐ z, mvPolynomialCoeff hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : CharZeroDerivationRankGermData g M) (e : Fin (g + 1) → CharZeroDerivationRankGermData g M)
            (V : intermediateFieldInProof_4 hM ρ), y b ≠ 0 →
            exteriorPowerMulti L (fun j => expInProof_10 hM ρ (e j)) =
              V • (algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) • m₀.algebraMapCoeff L _) →
            ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              matrixElim_4 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) ^ (g + 1)

def ArithmeticAbelianHeightsCondition_149 : Prop :=
  ExteriorPowerMultiCondition_2 → AlgebraMapCondition_23 → NumberFieldTopFormModelCondition_20 → NumberFieldTopFormModelCondition_15 →
    NumberFieldMatrixCondition_36 → NumberFieldMatrixCondition_31 → MatrixSiegelCondition_135 → MatrixSiegelCondition_2 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → MvPolynomialIsWeightedHomogeneous_4 g M N₁ →
      MatrixSiegelCondition_61 g M hM N₁


def PolynomialMvPolynomialCondition_10 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CharZeroDerivationRankGermData g M,
    ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), SiegelImpl τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * expInProof M τ c)
            (fun c => (t : ℂ) * expInProof_2 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixElim M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def ArithmeticAbelianHeightsCondition_396 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → PolynomialMvPolynomialCondition_10 g M) →
    ArithmeticAbelianHeightsCondition_345

end Arithmetic.AbelianHeights
