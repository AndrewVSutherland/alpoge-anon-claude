module
public import P.FaltingsHeightBounds.HeightConjectureDefs.TopFormModel
public import P.FaltingsHeightBounds.HeightConjectureDefs.MvPolynomialCoeff

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section MatrixLinearIndependentCondition

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def coordBlowupChartRing (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (b : CharZeroDerivationRankGermData g M) : Subalgebra L (intermediateFieldInProof_4 hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => expInProof_10 hM ρ c / expInProof_10 hM ρ b)

def subringInProof_118 [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (b : CharZeroDerivationRankGermData g M) :
    Subring (intermediateFieldInProof_4 hM ρ) :=
  Subring.closure ({k | ((algebraMap L (intermediateFieldInProof_4 hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => expInProof_10 hM ρ c / expInProof_10 hM ρ b)

def exteriorPowerMulti_2 (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (b : CharZeroDerivationRankGermData g M) (I : Fin g → CharZeroDerivationRankGermData g M) :
    ⋀[intermediateFieldInProof_4 hM ρ]^g Ω[intermediateFieldInProof_4 hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (expInProof_10 hM ρ (I j) / expInProof_10 hM ρ b)

end MatrixLinearIndependentCondition

def ExteriorPowerMultiCondition_3 {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace TopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def NumberFieldHeightOneSpectrum_127 : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLattice O (algebraMap L K' c) (m.algebraMapCoeff L' K')

def SubringValuationSubringCondition_2 : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, ExteriorPowerMultiCondition_3 (S k) (algebraMap L K c) (m.algebraMapCoeff L K)

end TopFormModel

def NumberFieldHeightOneSpectrum_120 : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlace w w' →
    ∀ c : L, normalizedLogAbs w w' (algebraMap L L' c) = normalizedLogAbs w w c

def MatrixSiegelCondition_11 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ c : CharZeroDerivationRankGermData g M, ∃ z : Fin g → ℂ, expInProof_2 M τ z c ≠ 0

def MatrixSiegelCondition_200 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ →
        ∀ c, expInProof_10 hM ρ c ≠ 0

def TopFormModelCondition : Prop := MatrixSiegelCondition_11 → MatrixSiegelCondition_200

def MatrixSiegelCondition_95 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ →
        ∀ O : ValuationSubring (intermediateFieldInProof_4 hM ρ), ∃ b, ∀ c,
          expInProof_10 hM ρ c / expInProof_10 hM ρ b ∈ O

def TopFormModelCondition_2 : Prop := MatrixSiegelCondition_200 → MatrixSiegelCondition_95

def MatrixSiegelCondition_58 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∀ b, ∃ (n : ℕ) (a : Fin n → intermediateFieldInProof_4 hM ρ)
            (I : Fin n → Fin g → CharZeroDerivationRankGermData g M), (∀ j, a j ∈ coordBlowupChartRing hM ρ b) ∧
              m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) = ∑ j, a j • exteriorPowerMulti_2 hM ρ b (I j)

def MatrixSiegelCondition_187 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ c : L, c ≠ 0 ∧ ∀ b, ExteriorPowerMultiCondition_3 (subringInProof_118 hM ρ b)
            (algebraMap L (intermediateFieldInProof_4 hM ρ) c) (m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ))

def TopFormModelCondition_4 : Prop := MatrixSiegelCondition_200 → MatrixSiegelCondition_58 → MatrixSiegelCondition_187

def MatrixSiegelCondition_192 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          m.SubringValuationSubringCondition_2

def TopFormModelCondition_3 : Prop := MatrixSiegelCondition_95 → MatrixSiegelCondition_187 → MatrixSiegelCondition_192

def NumberFieldTopFormModelCondition_12 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.SubringValuationSubringCondition_2 → m.NumberFieldHeightOneSpectrum_127

def NumberFieldTopFormModelCondition_9 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.NumberFieldHeightOneSpectrum_127 → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.eReal_2 w ≤ (normalizedLogAbs w w c : EReal)

def MatrixSiegelCondition_35 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.eReal_2 w

def NumberFieldTopFormModelCondition_6 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.eReal_2 w ≤ (normalizedLogAbs w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.eReal_2 w) → (Function.support m.eReal_2).Finite

def MatrixSiegelCondition_172 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.eReal_2 w ≤ (normalizedLogAbs w w c : EReal)

def MatrixSiegelCondition_57 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.eReal_2 w ≤ (normalizedLogAbs w w c : EReal)) ∧
          (Function.support m.eReal_2).Finite

end Arithmetic.AbelianHeights
