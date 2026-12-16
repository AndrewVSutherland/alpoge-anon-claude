module
public import P.FaltingsHeightBounds.HeightConjectureDefs.IsFractionRingCoeffNeZero

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def NumberFieldLogCondition_26 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def NumberFieldSupportCondition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def TopFormModelSmulCondition : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).eNNReal s = (‖s c‖₊ : ENNReal) ^ 2 * m.eNNReal s

def NumberFieldTopFormModelCondition_19 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).algebraMapCoeff L' K' = algebraMap L K' c • m.algebraMapCoeff L' K'

def NumberFieldTopFormModelCondition_10 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : TopFormModel L K g), m.SubringGenCondition_3 m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.algebraMapCoeff L' K' = m'.algebraMapCoeff L' K'

def NumberFieldTopFormModelCondition_7 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).eReal_2 w =
      m.eReal_2 w + ((-((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def NumberFieldTopFormModelCondition_14 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.Regular → (Function.support m.eReal_2).Finite → (∀ w, m.eReal_2 w ≠ ⊤ ∧ m.eReal_2 w ≠ ⊥) →
    m.eReal = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.eReal_2 w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.eNNReal s).toReal) : ℝ) : EReal)

def MvPolynomialVolumeCondition_3 : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def TopFormModelCoordCondition_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.eNNReal s = m'.eNNReal s

def TopFormModelENNRealCondition : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    m.ring = m'.ring → m.SubringGenCondition_3 m' → ∀ s : L →+* ℂ, m.eNNReal s = m'.eNNReal s

def TopFormModelCoordCondition_3 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    ∃ n n' : TopFormModel L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def MatrixSiegelCondition_22 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∀ (c : CharZeroDerivationRankGermData g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => expInProof_2 M τ (z + t • w) c

def MatrixSiegelCondition_62 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    (idealMvPolynomial_3 L i τ M).IsPrime

def MatrixSiegelCondition_29 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ P ∈ idealMvPolynomial_3 L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ idealMvPolynomial_3 L i τ M

def MatrixSiegelCondition_34 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CharZeroDerivationRankGermData g M) ∉ idealMvPolynomial_3 L i τ M

def MatrixSiegelCondition_191 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∃ x : Fin g → intermediateFieldInProof_4 hM ρ, IsTranscendenceBasis L x

def MatrixSiegelCondition_144 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∃ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular

def ArithmeticAbelianHeightsCondition_160 : Prop := MatrixSiegelCondition_22 → MatrixSiegelCondition_62

def ArithmeticAbelianHeightsCondition_393 : Prop := MvPolynomialVolumeCondition_3 → TopFormModelCoordCondition_2

def ArithmeticAbelianHeightsCondition_427 : Prop := MvPolynomialVolumeCondition_3 → TopFormModelENNRealCondition

def ArithmeticAbelianHeightsCondition_72 : Prop := NumberFieldTopFormModelCondition_19 → NumberFieldTopFormModelCondition_7

def ArithmeticAbelianHeightsCondition_358 : Prop :=
  MatrixSiegelCondition_29 → MatrixSiegelCondition_62 → MatrixSiegelCondition_191

def ArithmeticAbelianHeightsCondition_248 : Prop := MatrixSiegelCondition_191 → MatrixSiegelCondition_144

def NumberFieldIsTranscendenceBasis : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLattice O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def NumberFieldTopFormModelCondition_16 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    (m.valuationSubringAlgebraMap (K' := K') w w').Nonempty

def ArithmeticAbelianHeightsCondition_174 : Prop := NumberFieldIsTranscendenceBasis → NumberFieldTopFormModelCondition_16

end Arithmetic.AbelianHeights
