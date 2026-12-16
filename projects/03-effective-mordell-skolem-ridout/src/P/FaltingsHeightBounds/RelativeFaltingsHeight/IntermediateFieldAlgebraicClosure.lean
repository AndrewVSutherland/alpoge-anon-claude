module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition
public import P.FaltingsHeightBounds.ThetaUniformization.LevelMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.NumberFieldTopFormModelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def AlgebraMapRangeCondition_2 {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def SiegelRingHomCondition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) : Prop :=
  SiegelImpl τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => expInProof_10 hM ρ c) P = 0) ∧
    RingHomKerCondition_2 ρ s τ σ ε ∧ VolumeIcoMatrixCondition hM ρ s τ σ ε

def FiniteDimensionalIsCompositum_2 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def FiniteDimensionalIsGaloisCondition_3 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', AlgebraMapRangeCondition_2 (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def FiniteDimensionalIsGaloisCondition_4 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', AlgebraMapRangeCondition_2 (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def ArithmeticAbelianHeightsCondition_372 : Prop :=
  FiniteDimensionalIsCompositum_2 → FiniteDimensionalIsGaloisCondition_3 → FiniteDimensionalIsGaloisCondition_4

def AlgebraMapTopFormModelCondition_2 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : TopFormModel L E' g, ∃ n : TopFormModel L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.eNNReal s = m.eNNReal (s.comp (γ : L →+* L))

def CharZeroTopFormModelCondition : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : TopFormModel L E g),
    m.natDegreeIdentity ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.natDegreeIdentity = e • m'.natDegreeIdentity

def AlgebraMapTopFormModelCondition : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : TopFormModel L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.natDegreeIdentity = e • m'.natDegreeIdentity → n.natDegreeIdentity = Γ e • n'.natDegreeIdentity

def TopFormModelSmulCondition_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).natDegreeIdentity = algebraMap L K c • m.natDegreeIdentity

def FiniteDimensionalIsCompositum : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (TopFormModel L E' g) → Nonempty (TopFormModel K E g)

def NumberFieldIsGaloisCondition_34 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : TopFormModel L E' g, m.Regular → m'.Regular →
      ∃ a : L, a ≠ 0 ∧ m.natDegreeIdentity = algebraMap L E' a • m'.natDegreeIdentity) →
    (∀ (m m' : TopFormModel L E' g) (a : L), a ≠ 0 → m.natDegreeIdentity = algebraMap L E' a • m'.natDegreeIdentity →
      m'.Regular → m.Regular) →
    (∃ m₁ : TopFormModel L E' g, m₁.Regular) → Nonempty (TopFormModel K E g) →
    ∃ m : TopFormModel K E g, m.Regular ∧ ∃ m' : TopFormModel L E' g, m'.Regular ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))

def ArithmeticAbelianHeightsCondition_366 : Prop :=
  NumberFieldIsCompositumCondition → FiniteDimensionalIsGaloisCondition_4 → AlgebraMapTopFormModelCondition_2 → CharZeroTopFormModelCondition → AlgebraMapTopFormModelCondition →
    NumberFieldIsGaloisCondition_34

def NumberFieldIsCompositumCondition_5 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : TopFormModel K E g) (m' : TopFormModel L E' g), m.Regular → m'.Regular →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))) →
      m'.eReal = ((finrank K L : ℝ) : EReal) * m.eReal

def ArithmeticAbelianHeightsCondition_238 : Prop :=
  NumberFieldIsCompositumCondition_3 → NumberFieldHeightOneSpectrum_23 → NumberFieldAlgebraMapCondition_3 →
    NumberFieldIsCompositumCondition_5

def MvPolynomialMatrixCondition_17 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g),
    SiegelRingHomCondition hM ρ s τ σ ε → MvPolynomialIsHomogeneousCondition_38 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (icoMatrix τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvPolynomialCoeff hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ icoMatrix τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ icoMatrix τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def ArithmeticAbelianHeightsCondition_384 : Prop :=
  MatrixSiegelCondition_70 → MatrixSiegelCondition_68 → MvPolynomialMatrixCondition_17

def MvPolynomialMatrixCondition_13 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (c : ℂ),
    SiegelRingHomCondition hM ρ s τ σ ε → ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 →
    (∀ᵐ z, mvPolynomialCoeff hM m s τ σ ε z = c) →
    m.eNNReal s = (‖c‖₊ : ENNReal) ^ 2 * volume (icoMatrix τ M)

def ArithmeticAbelianHeightsCondition_294 : Prop :=
  MatrixSiegelCondition_115 → IsOpenMeasurableSetCondition → MvPolynomialMatrixCondition_17 → MvPolynomialTopFormModelCondition →
    TopFormModelCoordCondition_2 → MvPolynomialMatrixCondition_13

def MatrixMvPolynomialCondition_34 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
    SiegelImpl τ → RingHomKerCondition L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => expInProof_10 hM ρ c) P = 0

def ArithmeticAbelianHeightsCondition_371 : Prop :=
  MatrixSiegelCondition_29 → MatrixSiegelCondition_34 → MatrixMvPolynomialCondition_34

def MatrixSiegelCondition_124 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
            (ε : CharZeroDerivationRankGermData g M → ℂ), SiegelRingHomCondition hM ρ s τ' σ ε

def MatrixSiegelCondition_154 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ (m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (a : L),
          a ≠ 0 → m.natDegreeIdentity = algebraMap L (intermediateFieldInProof_4 hM ρ) a • m'.natDegreeIdentity → m'.Regular →
          m.Regular

def ArithmeticAbelianHeightsCondition_215 : Prop :=
  MatrixSiegelCondition_124 → NumberFieldMvPolynomialCondition_76 → MvPolynomialMatrixCondition_5 → NumberFieldMvPolynomialCondition_63 →
    MatrixSiegelCondition_34 → MvPolynomialMatrixCondition_13 → MatrixSiegelCondition_154

def MatrixSiegelCondition_116 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          m'.Regular → m.SubringGenCondition_3 m' → ∀ s : L →+* ℂ, m.eNNReal s = m'.eNNReal s

def ArithmeticAbelianHeightsCondition_353 : Prop :=
  MatrixSiegelCondition_124 → NumberFieldMvPolynomialCondition_76 → MvPolynomialMatrixCondition_5 → NumberFieldMvPolynomialCondition_63 →
    MatrixSiegelCondition_34 → MvPolynomialMatrixCondition_13 → MatrixSiegelCondition_116

def MatrixSiegelCondition_71 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          m.Regular → m'.Regular →
          ∃ a : L, a ≠ 0 ∧ m.natDegreeIdentity = algebraMap L (intermediateFieldInProof_4 hM ρ) a • m'.natDegreeIdentity

def ArithmeticAbelianHeightsCondition_278 : Prop :=
  NumberFieldMvPolynomialCondition_122 → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    MatrixSiegelCondition_23 g M hM) → ArithmeticAbelianHeightsCondition_22 → ExpModLtCondition → MatrixEquivCondition_3 →
    MatrixSiegelCondition_71

def MatrixSiegelCondition_137 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IdealMvPolynomialCondition_10 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ → ∀ m m' : TopFormModel L (intermediateFieldInProof_4 hM ρ) g,
          m.Regular → m'.Regular → m.eReal = m'.eReal

def ArithmeticAbelianHeightsCondition_352 : Prop :=
  MatrixSiegelCondition_71 → MatrixSiegelCondition_57 → MatrixSiegelCondition_40 → NumberFieldTopFormModelCondition_7 → MatrixSiegelCondition_116 →
    TopFormModelSmulCondition_2 → NumberFieldTopFormModelCondition_10 → TopFormModelSmulCondition → MatrixSiegelCondition_137

def IntermediateFieldAlgebraicClosure_7 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    A.MatrixDimCondition_2 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) → ∃ m : TopFormModel K A.functionField A.dim, m.Regular ∧
      ∃ h : ℝ, m.eReal = (h : EReal)

def IntermediateFieldAlgebraicClosure_6 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    A.MatrixDimCondition_2 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) → ∀ m m' : TopFormModel K A.functionField A.dim,
      m.Regular → m'.Regular → m.eReal = m'.eReal

end Arithmetic.AbelianHeights
