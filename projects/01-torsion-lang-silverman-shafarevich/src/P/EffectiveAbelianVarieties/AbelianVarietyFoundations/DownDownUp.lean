module
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.HeightBelow
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Neron Dual SmoothPlaces NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev GroundImpl : Type := IntermediateField ℚ AlgebraicClosureCarrier

def IsIntegralCondition_2 (c : AlgebraicClosureCarrier) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def CoeffIsIntegralCondition (L : GroundImpl) (P : MvPolynomial (Fin G) AlgebraicClosureCarrier) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev derivationInProof_2 (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) AlgebraicClosureCarrier →+* AlgebraicClosureCarrier := MvPolynomial.eval fun i => u₀ i

structure GroundMvPolynomialMonicDownData (L : GroundImpl) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) AlgebraicClosureCarrier)
    (Φ : (MvPolynomial (Fin G) AlgebraicClosureCarrier)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  fueterPolyaConjectureStatement : CoeffIsIntegralCondition L l ∧ ∀ i, CoeffIsIntegralCondition L (Φ.coeff i)
  leading : IsIntegralCondition_2 (derivationInProof_2 u₀ l) n
  simple : ∃ a b r, (∀ i, CoeffIsIntegralCondition L (coeff a i) ∧ CoeffIsIntegralCondition L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    IsIntegralCondition_2 (derivationInProof_2 u₀ r) n

variable [Algebra AlgebraicClosureCarrier ℂ]

abbrev algebraMapIdentity (K : GroundImpl) : K →+* ℂ := (algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap K AlgebraicClosureCarrier)

def ArithmeticAbelianHeightsCondition_2 (σ : ℂ ≃+* ℂ) (L : GroundImpl) : Prop := ∀ c, σ (algebraMapIdentity L c) = algebraMapIdentity L c

def MvPolynomialBoundedDegreeCondition_4 {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range t)) y

def MvPolynomialAevalCondition_17 (s : FieldPointAbsoluteValueStrictData) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J AlgebraicClosureCarrier, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def valueImpl {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation AlgebraicClosureCarrier ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure GroundIsIntegralAlgebraMapDownData (L : GroundImpl) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → AlgebraicClosureCarrier) : Prop where
  fueterPolyaConjectureStatement : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬ArithmeticAbelianHeightsCondition_2 σ L → ∑ j, σ (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * algebraMap AlgebraicClosureCarrier ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def ArithmeticAbelianHeightsCondition_4 (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def AlgOfSizeQuotOfSizeCondition (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def IsIntegralCondition_3 [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → AlgebraicClosureCarrier) (T : ι × ι → ι × ι → AlgebraicClosureCarrier),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def InrInlCarrier (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ AlgebraicClosureCarrier) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def matrixIdentity_3 (b : W) (i : ι) : ℂ := p b i / p b (f none)

def vEqAlgebraicIndependent (b : W) (i : Fin G) : ℂ := matrixIdentity_3 p f b (f (some i))

def EvalMvPolynomialCondition (L : GroundImpl) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) AlgebraicClosureCarrier)
    (Φ : ι → (MvPolynomial (Fin G) AlgebraicClosureCarrier)[X]) : Prop := ∀ i, GroundMvPolynomialMonicDownData L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (vEqAlgebraicIndependent p f b)).toRingHom (MvPolynomial.aeval (vEqAlgebraicIndependent p f b) (l i) * matrixIdentity_3 p f b i) = 0
end

variable {K : GroundImpl} (A : AbelianVariety K)

variable {A} in
def PointsCondition (σ : ℂ ≃+* ℂ) (P P' : A.points (algebraMapIdentity K)) : Prop := ∃ h, A.pointsInProof (σ : ℂ →+* ℂ) h P = P'

structure UniformlyEncardCondition (L : GroundImpl) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.points (algebraMapIdentity K)
  up : A.points (algebraMapIdentity K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  valueNeZero_53 : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  hMap_36 : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → ∀ b, ∃ b', ArithmeticAbelianHeightsCondition_4 p σ b b'
  hMap_96 : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → ∀ b b' c c', ArithmeticAbelianHeightsCondition_4 p σ b b' → ArithmeticAbelianHeightsCondition_4 p σ c c' → ArithmeticAbelianHeightsCondition_4 p σ (b - c) (b' - c')
  pointsConditionDown : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → ∀ b b', ArithmeticAbelianHeightsCondition_4 p σ b b' → PointsCondition σ (down b) (down b')
  pointsCondition_5 : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → ∀ a a', PointsCondition σ a a' → ArithmeticAbelianHeightsCondition_4 p σ (up a) (up a')
  fourNeZeroFwd : IsIntegralCondition_3 p n
  dependent : InrInlCarrier p G
  equations : ∃ u₀ l Φ, EvalMvPolynomialCondition p f L δ n u₀ l Φ
  specIdentity : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent AlgebraicClosureCarrier (vEqAlgebraicIndependent p f b) ∧ AdditiveToMulCondition (down b) χ

def PointsIntermediateFieldCondition (φ : A.functionField) (x : Fin g → A.functionField) : Prop :=
  (∀ (P : A.points (algebraMapIdentity K)) χ, AdditiveToMulCondition P χ →
    ∃ χ', AdditiveToMulCondition (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range χ)) ∧
  ∀ (P R : A.points (algebraMapIdentity K)) χ χ' (B : IntermediateField AlgebraicClosureCarrier ℂ), AdditiveToMulCondition P χ → AdditiveToMulCondition R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, AdditiveToMulCondition (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation AlgebraicClosureCarrier ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → valueImpl φ x ζ D = valueImpl φ x χ D ∨ valueImpl φ x ζ D = -valueImpl φ x χ D

omit [Algebra AlgebraicClosureCarrier ℂ]

def SubmonoidCondition_3 (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : GroundImpl) [NumberField K] (A : AbelianVariety K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) → A.dim ≠ 0 →
    ∃ (_ : Algebra AlgebraicClosureCarrier ℂ) (L : GroundImpl) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (UniformlyEncardCondition A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end Arithmetic.AbelianHeights.RelativeForm
