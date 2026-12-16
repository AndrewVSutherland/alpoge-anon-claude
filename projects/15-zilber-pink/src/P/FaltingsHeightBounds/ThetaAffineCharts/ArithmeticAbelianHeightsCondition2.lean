module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module MvPolynomial MeasureTheory

def MatrixSiegelCondition_136 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ c : CharZeroDerivationRankGermData g M, Differentiable ℂ fun z => expInProof_2 M τ z c

def MatrixSiegelCondition_27 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (b : CharZeroDerivationRankGermData g M) (z : Fin g → ℂ),
      expInProof_2 M τ z b ≠ 0 → ∃ I : Fin g → CharZeroDerivationRankGermData g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def MatrixSiegelCondition_194 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (φ : coordBlowupChartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) →
            (∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
              ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, expInProof_2 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                expInProof_2 M τ z c / expInProof_2 M τ z b

def MatrixSiegelCondition_201 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (r : intermediateFieldInProof_4 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | expInProof_2 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldInProof_4 hM ρ)) : F) z = H z) → r ∈ coordBlowupChartRing hM ρ b

def MatrixSiegelCondition_178 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ →
      ∀ (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (r : Fin g → intermediateFieldInProof_4 hM ρ),
        ∃ J : intermediateFieldInProof_4 hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) ∧
          ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediateFieldInProof_4 hM ρ)) : F) z * mvPolynomialCoeff hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediateFieldInProof_4 hM ρ)) : F)) z (Pi.single k 1)).det

def MatrixSiegelCondition_132 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, mvPolynomialCoeff hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def MatrixSiegelCondition_199 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : CharZeroDerivationRankGermData g M) (I : Fin g → CharZeroDerivationRankGermData g M),
            ∃ J ∈ coordBlowupChartRing hM ρ b, exteriorPowerMulti_2 hM ρ b I = J • m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) ∧
              ∀ᵐ z, c * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediateFieldInProof_4 hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
                (Pi.single k 1)).det

def ArithmeticAbelianHeightsCondition_437 : Prop :=
  MatrixSiegelCondition_136 → MatrixSiegelCondition_178 → MatrixSiegelCondition_132 → MatrixSiegelCondition_201 →
    MatrixSiegelCondition_199

def MatrixSiegelCondition_188 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
          ∀ b : CharZeroDerivationRankGermData g M, ∃ (n : ℕ) (a J : Fin n → intermediateFieldInProof_4 hM ρ)
            (I : Fin n → Fin g → CharZeroDerivationRankGermData g M),
            (∀ k, a k ∈ coordBlowupChartRing hM ρ b ∧ J k ∈ coordBlowupChartRing hM ρ b ∧
              exteriorPowerMulti_2 hM ρ b (I k) = J k • m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ)) ∧
            ∑ k, a k * J k = 1

def ArithmeticAbelianHeightsCondition_464 : Prop :=
  MatrixSiegelCondition_136 → MatrixSiegelCondition_27 → MatrixSiegelCondition_194 → MatrixSiegelCondition_199 → MatrixSiegelCondition_188

def ArithmeticAbelianHeightsCondition_71 : Prop := MatrixSiegelCondition_188 → MatrixSiegelCondition_58

theorem arithmeticAbelianHeights_339 (reflInProof_11 : MatrixSiegelCondition_136) (reflInProof_13 : MatrixSiegelCondition_27)
    (reflInProof_15 : MatrixSiegelCondition_194) (updateInProof_19 : MatrixSiegelCondition_201) (schemeInProof_21 : MatrixSiegelCondition_178)
    (reflInProof_16 : MatrixSiegelCondition_132) (reflInProof_10 : ArithmeticAbelianHeightsCondition_437) (reflInProof_14 : ArithmeticAbelianHeightsCondition_464)
    (spanInProof_20 : ArithmeticAbelianHeightsCondition_71) : MatrixSiegelCondition_58 :=
  spanInProof_20 (reflInProof_14 reflInProof_11 reflInProof_13 reflInProof_15 (reflInProof_10 reflInProof_11 schemeInProof_21 reflInProof_16 updateInProof_19))

def MatrixSiegelCondition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ c : CharZeroDerivationRankGermData g M, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ

def AnalyticOnNhdUnivCondition : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def MatrixSiegelCondition_69 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (CharZeroDerivationRankGermData g M) L),
      Q ∉ idealMvPolynomial_3 L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q ≠ 0

def ArithmeticAbelianHeightsCondition_74 : Prop := MatrixSiegelCondition → AnalyticOnNhdUnivCondition → MatrixSiegelCondition_69

def ArithmeticAbelianHeightsCondition_63 : Prop := MatrixSiegelCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_178

def MatrixSiegelCondition_15 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ p : CharZeroDerivationRankGermData g M → ℂ, p ≠ 0 →
      (∀ P ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * expInProof_2 M τ z c

def MatrixSiegelCondition_31 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → intermediateFieldInProof_4 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediateFieldInProof_4 hM ρ)) : F) z = 0) →
          ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def ArithmeticAbelianHeightsCondition_89 : Prop :=
  MatrixSiegelCondition_11 → MatrixSiegelCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_15 →
    MatrixSiegelCondition_31 → MatrixSiegelCondition_194

def MatrixSiegelCondition_30 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (φ : coordBlowupChartRing hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) →
            (∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
              ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k) →
            expInProof_2 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                expInProof_2 M τ z₀ c / expInProof_2 M τ z₀ b) →
            ∀ r : intermediateFieldInProof_4 hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldInProof_4 hM ρ)) : F) z = H z) →
            ∃ s t : coordBlowupChartRing hM ρ b, φ t ≠ 0 ∧ r * t = s

def MatrixSiegelCondition_185 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (r : intermediateFieldInProof_4 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | expInProof_2 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldInProof_4 hM ρ)) : F) z = H z) → r ∈ coordBlowupChartRing hM ρ b

def ArithmeticAbelianHeightsCondition_80 : Prop :=
  MatrixSiegelCondition → AnalyticOnNhdUnivCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_194 →
    MatrixSiegelCondition_30 → MatrixSiegelCondition_185

def ArithmeticAbelianHeightsCondition_60 : Prop :=
  MatrixSiegelCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_178 → MatrixSiegelCondition_132 →
    MatrixSiegelCondition_185 → MatrixSiegelCondition_199

def ArithmeticAbelianHeightsCondition_61 : Prop :=
  MatrixSiegelCondition → MatrixSiegelCondition_69 → MatrixSiegelCondition_27 → MatrixSiegelCondition_194 → MatrixSiegelCondition_199 →
    MatrixSiegelCondition_188

theorem arithmeticAbelianHeights_68 (reflInProof_9 : MatrixSiegelCondition_11) (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    (reflInProof_13 : MatrixSiegelCondition_27) (hMulDistinct_3 : MatrixSiegelCondition_15) (overIndep_2 : MatrixSiegelCondition_31)
    (hLoc : MatrixSiegelCondition_30) (reflInProof_16 : MatrixSiegelCondition_132)
    (reflInProof_17 : ArithmeticAbelianHeightsCondition_74) (reflInProof_20 : ArithmeticAbelianHeightsCondition_63) (reflInProof_19 : ArithmeticAbelianHeightsCondition_89)
    (reflInProof_18 : ArithmeticAbelianHeightsCondition_80) (reflInProof_10 : ArithmeticAbelianHeightsCondition_60)
    (reflInProof_14 : ArithmeticAbelianHeightsCondition_61) (spanInProof_20 : ArithmeticAbelianHeightsCondition_71) : MatrixSiegelCondition_58 := by
  have existsMemOfMeasureNeZeroOfAe := reflInProof_17 hAn reflInProof_12
  have reflInProof_15 := reflInProof_19 reflInProof_9 hAn existsMemOfMeasureNeZeroOfAe hMulDistinct_3 overIndep_2
  exact spanInProof_20 (reflInProof_14 hAn existsMemOfMeasureNeZeroOfAe reflInProof_13 reflInProof_15 (reflInProof_10 hAn existsMemOfMeasureNeZeroOfAe (reflInProof_20 hAn existsMemOfMeasureNeZeroOfAe) reflInProof_16 (reflInProof_18 hAn reflInProof_12 existsMemOfMeasureNeZeroOfAe reflInProof_15 hLoc)))

end Arithmetic.AbelianHeights
