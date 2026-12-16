module
public import P.FaltingsHeightBounds.HeightConjectureDefs.AbelianVariety
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module MvPolynomial

def IntermediateFieldAlgebraicClosure_11 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
      finrank ℚ K = d → A.dim = g → A.MatrixDimCondition_2 →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
      ∀ m : TopFormModel K A.functionField g, m.Regular →
        m.eReal ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def IntermediateFieldAlgebraicClosure_3 : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → SiegelImpl Ω → A.ToOverOpensCondition_2 σ Ω →
      (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : CharZeroDerivationRankGermData A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        ArithmeticAbelianHeightsCondition i (expInProof M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.AlgebraicClosureCondition_2 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def IntermediateFieldAlgebraicClosure_4 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), SiegelImpl Ω → A.ToOverOpensCondition_2 σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CharZeroDerivationRankGermData A.dim M → L), i.comp (algebraMap K L) = σ →
      ArithmeticAbelianHeightsCondition i (expInProof M Ω) y → A.AlgebraicClosureCondition_2 (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L →ₐ[L] F)
      (φ : A.functionField →+* intermediateFieldInProof_4 hM ρ), RingHomKerCondition L i Ω M F ρ ∧
      IsCompositum (algebraMap K L) (algebraMap K A.functionField)
        (algebraMap L (intermediateFieldInProof_4 hM ρ)) φ

def NumberFieldIsCompositumCondition : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : TopFormModel K E g, ∃ m' : TopFormModel L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))

def NumberFieldAlgebraMapCondition_3 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def NumberFieldIsCompositumCondition_4 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : TopFormModel K E g) (m' : TopFormModel L E' g), m.Regular → m'.Regular →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.eReal_4 ≤ ((finrank K L : ℝ) : EReal) * m.eReal_4

def NumberFieldIsCompositumCondition_3 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : TopFormModel K E g) (m' : TopFormModel L E' g), m.Regular → m'.Regular →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.eReal_2 w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.eReal_2 w

def NumberFieldHeightOneSpectrum_23 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def ArithmeticAbelianHeightsCondition_461 : Prop :=
  NumberFieldIsCompositumCondition_3 → NumberFieldHeightOneSpectrum_23 → NumberFieldIsCompositumCondition_4

def AbelianVarietyFunctionFieldCondition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (x : A.functionField), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.functionField)

def NumberFieldIsCompositumCondition_2 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : TopFormModel K E g, m.Regular → ∃ m' : TopFormModel L E' g, m'.Regular ∧
      ((finrank K L : ℝ) : EReal) * m.eReal ≤ m'.eReal

def ArithmeticAbelianHeightsCondition_208 : Prop :=
  NumberFieldIsCompositumCondition → NumberFieldAlgebraMapCondition_3 → NumberFieldIsCompositumCondition_4 → NumberFieldIsCompositumCondition_2

def NumberFieldIsGaloisCondition_48 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def ArithmeticAbelianHeightsCondition_146 : Prop := NumberFieldIsGaloisCondition_9 → NumberFieldIsGaloisCondition_48

end Arithmetic.AbelianHeights
