module
public import P.FaltingsHeightBounds.HeightConjectureDefs.AbelianVariety
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module Matrix AlgebraicGeometry Height

def logIdeal_6 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K

def FromColsCondition {F : Type} [Field F] {A : AbelianVariety F} {σ : F →+* ℂ} {G : ℕ}
    (u : (Fin A.dim → ℂ) →+ A.points σ) (τ : Matrix (Fin G) (Fin G) ℂ)
    (N : Matrix (Fin G) (Fin A.dim) ℂ) (R : Matrix (Fin A.dim) (Fin G) ℂ) : Prop :=
  (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
    (∀ m : Fin G ⊕ Fin G → ℤ, u (R *ᵥ fromCols τ 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
    ∀ v, u v = 0 ↔ ∃ m : Fin G ⊕ Fin G → ℤ, N *ᵥ v = fromCols τ 1 *ᵥ fun j => (m j : ℂ)

def AlgebraicClosureAbelianVariety {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (w : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) →
    AbelianVariety.IsInertiaAt w γ → ∀ x ∈ L, γ x = x

def AlgebraicClosureCondition (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) → ∀ x ∈ L, γ x ∈ L

def IntermediateFieldAlgebraicClosure_12 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ 8 ∣ M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ,
    ∃ (D : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.AlgebraicClosureIsInertiaAtCondition w) → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CharZeroDerivationRankGermData (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        SiegelImpl τ ∧ ArithmeticAbelianHeightsCondition i (expInProof M τ) y ∧ finrank ℚ L ≤ D ∧
          FromColsCondition u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + ε) * logIdeal_6 K S + C

def IntermediateFieldAlgebraicClosure_15 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ, ∃ D : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.AlgebraicClosureIsInertiaAtCondition w) → AbelianVariety.AbelianVarietyToOverOpensToOverData t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : CharZeroDerivationRankGermData (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ SiegelImpl τ ∧ ArithmeticAbelianHeightsCondition i (expInProof M τ) y ∧ finrank ℚ L ≤ D ∧
          FromColsCondition u τ N R ∧
          ∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AlgebraicClosureAbelianVariety w L

def IntermediateFieldAlgebraicClosure_19 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AlgebraicClosureAbelianVariety w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ logIdeal_6 K S + C

def IntermediateFieldAlgebraicClosure_26 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L], K ≤ L →
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      finrank ℚ L' ≤ (finrank ℚ L).factorial ∧ AlgebraicClosureCondition K L' ∧
      ∀ w : HeightOneSpectrum (𝓞 K), AlgebraicClosureAbelianVariety w L → AlgebraicClosureAbelianVariety w L'

def IntermediateFieldAlgebraicClosure_27 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] (h : K ≤ L),
    AlgebraicClosureCondition K L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois K L

def IntermediateFieldAlgebraicClosure_24 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L] (h : K ≤ L),
    AlgebraicClosureCondition K L → ∀ w : HeightOneSpectrum (𝓞 K), AlgebraicClosureAbelianVariety w L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def NumberFieldHeightOneSpectrum_66 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ w.asIdeal → w ∈ T) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def NumberFieldLogCondition_23 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    Real.log |(discr F : ℝ)| / finrank ℚ F ≤ Real.log |(discr L : ℝ)| / finrank ℚ L

end Arithmetic.AbelianHeights
