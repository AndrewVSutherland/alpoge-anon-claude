module
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.DownDownUp

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Neron Dual SmoothPlaces NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def SubfieldCountableCondition_4 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def ValuationCondition_22 : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def AlgebraicIndependentAlgebraMap : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (s : FieldPointAbsoluteValueStrictData) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), MvPolynomialAevalCondition_17 s w T) ∧
  ∀ (w : _) (T : J → ℂ), MvPolynomialAevalCondition_17 s w T → AlgebraicIndependent AlgebraicClosureCarrier T ∧ (∀ c, w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, MvPolynomialBoundedDegreeCondition_4 T y → ∃ c, w y = s.v c

def IntermediateFieldAlgebraicCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField AlgebraicClosureCarrier ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation AlgebraicClosureCarrier ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation AlgebraicClosureCarrier ℂ ℂ) y,
  MvPolynomialBoundedDegreeCondition_4 t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField AlgebraicClosureCarrier ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def IntermediateFieldAlgebraicCondition_2 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField AlgebraicClosureCarrier ℂ), AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim u t) →
  ((∀ y ∈ B, MvPolynomialBoundedDegreeCondition_4 u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent AlgebraicClosureCarrier x →
    (∀ j, MvPolynomialBoundedDegreeCondition_4 t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent AlgebraicClosureCarrier z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def CoeffEvalCondition_2 {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def FiniteDimensionalIsGaloisCondition_2 (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def MatrixLeadCondition : Prop := FiniteDimensionalIsGaloisCondition_2 fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def AlgebraMapFieldRangeCondition : Prop := FiniteDimensionalIsGaloisCondition_2 fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → CoeffEvalCondition_2 w (algebraMap E N).fieldRange y

def ValuationSubfieldCondition : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ CoeffEvalCondition_2 w E y

def GroundNumberFieldCondition_27 (P : ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), MvPolynomialAevalCondition_17 s w T → E = Subfield.closure (Set.range (algebraMapIdentity K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ CoeffEvalCondition_2 w E y) → P K J w T M

def DerivationCondition_9 : Prop := GroundNumberFieldCondition_27 fun _ _ _ w T M => ∀ (D : Derivation AlgebraicClosureCarrier ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def AlgebraMapComapCondition_2 (P : ∀ (K : GroundImpl) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := GroundNumberFieldCondition_27 fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), BijectiveOfRealCondition K x → ζ.comp (algebraMap K F) = algebraMapIdentity K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def AlgebraMapComapCondition : Prop := AlgebraMapComapCondition_2 fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, BijectiveOfRealCondition K T ∧ ContinuousOnPtsCondition (v.comap (algebraMap K F)) v T

def ComapAlgebraMapCondition_2 : Prop := AlgebraMapComapCondition_2 fun K _ F _ _ g v => ∃ T : Fin g → F, BijectiveOfRealCondition K T ∧
  ContinuousOnPtsCondition (v.comap (algebraMap K F)) v T ∧ ∀ y, CoeffEvalCondition_2 v (adjoin K (Set.range T)).toSubfield y

def SubalgebraIsSmoothPlaceCondition : Prop := AlgebraMapComapCondition_2 fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, IsSmoothPlace K O ∧
  ∀ y ∈ O, v y ≤ 1

def DerivationValuationCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation AlgebraicClosureCarrier ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', natDegreeIdentity L φ x = natDegreeIdentity L φ' x' → valueImpl φ x χ D = valueImpl φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → RegularOn L O (natDegreeIdentity L φ x) →
      w (valueImpl φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation AlgebraicClosureCarrier ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (valueImpl φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (valueImpl φ x χ (E ∘ I))

def AlgebraMapAdjoinCondition_2 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ], NumberFieldCondition_15 fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap AlgebraicClosureCarrier ℂ).comp a → ∃ b : F →ₐ[AlgebraicClosureCarrier] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin AlgebraicClosureCarrier (Set.range χ)

def AddSubmonoidEuclideanSpaceCondition : Prop := IntermediateFieldNumberField_3 fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F)
  (ψ : A.functionField →+* F), IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧ ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra AlgebraicClosureCarrier ℂ], PointsIntermediateFieldCondition A m.coeff fun j => m.coord j

def GroundNumberFieldCondition_15 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (A : AbelianVariety K) (g : ℕ) φ
  (x : Fin g → A.functionField) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.points (algebraMapIdentity K)) (χ : Option R → A.functionField →+* ℂ), BijectiveOfRealCondition K x → PointsIntermediateFieldCondition A φ x →
  AlgebraicIndependent AlgebraicClosureCarrier (Function.uncurry t) → (∀ r, AdditiveToMulCondition (P r) (χ r) ∧ ∀ y, MvPolynomialBoundedDegreeCondition_4 (t r) (χ r y)) →
    ∃ ζ, AdditiveToMulCondition (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation AlgebraicClosureCarrier ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      valueImpl φ x ζ D = valueImpl φ x (χ none) D ∨ valueImpl φ x ζ D = -valueImpl φ x (χ none) D

def GroundNumberFieldCondition_23 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (L : GroundImpl) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → AlgebraicClosureCarrier), GroundIsIntegralAlgebraMapDownData L (discr L).natAbs θ θ'

def GroundNumberFieldCondition_26 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (L : GroundImpl) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) AlgebraicClosureCarrier) (Φ : ι → _), n ≠ 0 → (∀ i, GroundMvPolynomialMonicDownData L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : GroundImpl) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → AlgebraicClosureCarrier), L ≤ L' ∧
      (∀ i α, ((Φ i).map (derivationInProof_2 u₀)).IsRoot α → α ∈ L') ∧
      GroundIsIntegralAlgebraMapDownData L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def FormKerGtLatticeFormData : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (L : GroundImpl) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → AlgebraicClosureCarrier) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), GroundIsIntegralAlgebraMapDownData L m θ θ' → AlgebraicIndependent AlgebraicClosureCarrier T →
  (∀ r r', ArithmeticAbelianHeightsCondition_2 ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent AlgebraicClosureCarrier fun a : R × I => ∑ j, τ a.1 (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * T (a.2, j)

def GroundDerivationCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (L L' : GroundImpl) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → AlgebraicClosureCarrier) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), GroundMvPolynomialMonicDownData L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (derivationInProof_2 u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → MvPolynomialAevalCondition_17 s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, algebraMapIdentity L' c ∈ N) →
      ArithmeticAbelianHeightsCondition_2 τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def GroundNumberFieldCondition_29 (P : ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (A : AbelianVariety K) (L : GroundImpl) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), UniformlyEncardCondition A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (A : AbelianVariety K) (L : GroundImpl) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : UniformlyEncardCondition A L W ι G δ n), P K A L W ι G δ n 𝒞

def SubfieldCountableCondition_6 : Prop := GroundNumberFieldCondition_29 fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, algebraMapIdentity L c ∈ B) → (∀ b χ, AdditiveToMulCondition (𝒞.down b) χ → AlgOfSizeQuotOfSizeCondition 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, AdditiveToMulCondition a χ → (∀ y, χ y ∈ B) → AlgOfSizeQuotOfSizeCondition 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, AlgOfSizeQuotOfSizeCondition 𝒞.p B b → AlgOfSizeQuotOfSizeCondition 𝒞.p B c → AlgOfSizeQuotOfSizeCondition 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent AlgebraicClosureCarrier u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ vEqAlgebraicIndependent 𝒞.p 𝒞.f b = u ∧ AdditiveToMulCondition (𝒞.down b) χ

def AdjoinRangeCondition_11 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), InrInlCarrier p G →
  ∀ z : Option (Fin G) → adjoin AlgebraicClosureCarrier (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent AlgebraicClosureCarrier z

def IntermediateFieldValuationCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ], ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField AlgebraicClosureCarrier ℂ) (w : Valuation ℂ ℝ≥0), ValuationPlaceFrameData s v T → Countable B →
  (∀ c, w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[AlgebraicClosureCarrier] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def AddValuationCondition_2 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation AlgebraicClosureCarrier ℂ ℂ), IsIntegralCondition_3 p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def FunctionFieldAlgebraMapCondition (P : ∀ [Algebra AlgebraicClosureCarrier ℂ] (K : GroundImpl) [NumberField K] (A : AbelianVariety K) (L : GroundImpl) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), UniformlyEncardCondition A L W ι G δ n → A.functionField →
      (Fin g → A.functionField) → FieldPointAbsoluteValueStrictData → ℝ≥0∞ → Prop) : Prop := GroundNumberFieldCondition_29 fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.functionField) (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (ψ : A.functionField →+* F) s,
    IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ → BijectiveOfRealCondition K x → PointsIntermediateFieldCondition A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (valuationInProof_3 s (ψ φ) (ψ ∘ x))

def TangentImpl : Prop := FunctionFieldAlgebraMapCondition fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation AlgebraicClosureCarrier ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent AlgebraicClosureCarrier (vEqAlgebraicIndependent 𝒞.p 𝒞.f b) →
  AdditiveToMulCondition (𝒞.down b) χ → (∀ c, w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c) →
  (∀ y, MvPolynomialBoundedDegreeCondition_4 (vEqAlgebraicIndependent 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (matrixIdentity_3 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (vEqAlgebraicIndependent 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (valueImpl φ x χ (E ∘ I)) : ℝ≥0)

def PrimeCharPCondition : Prop := FunctionFieldAlgebraMapCondition fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ smoothMultipliers K (𝓞 K) (natDegreeIdentity K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def DimFunctionFieldCondition : Prop := IntermediateFieldNumberField_3 fun K _ A m => A.dim = 0 → ∃ ψ : A.functionField →+* AlgebraicClosureCarrier,
  IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧ ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ PosMatrixSubData (algebraMap K AlgebraicClosureCarrier)
    (smoothMultipliers K (𝓞 K) (m.algebraMapCoeff K A.functionField)) (ψ m.coeff) fun j => ψ (m.coord j)

def TopFormModelCoeffCondition_4 : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : TopFormModel L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K),
    ∀ s : FieldPointAbsoluteValueStrictData, s.v (n * a c) * valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → EventuallyDegreeBelowCondition m H →
      H + Real.log n ≤ H' → DegreeBelowInProof m (smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K)) H'

def SubmonoidConditionCondition_4 : Prop := ∀ c, SubmonoidCondition_3 c → EventuallyFunctionFieldCondition_3 fun g d => g * ((c g d + 7) * c g d)

structure DualDualConditionExpansionData : Prop extends DualDualConeConditionFreeRingData where
  hcoeffHderivFreeRing_2 : IsAlgClosedIsSeparableCondition
  hcoeffHderivFreeRing : ArithmeticAbelianHeightsCondition_6
  freeRingHruleMatrix : FilterCondition_6
  freeRingFilterCondition : MetricDistPData
  between : TagCondition_2
  factsHprodFreeRing : NumberFieldAbelianVarietyCondition_10
  evalIdentity_25 : PrimeCharPCondition_13
  hgenCoeff : TopFormModelCoeffCondition
  submoduleCarrier : TopFormModelSubmoduleCondition
  valuationSubringInProof_21 : NumberFieldHeightOneSpectrum_8
  ackGt : IsNeronIsProperCondition
  factorialGtAck : ∃ R C, IntermediateFieldNumberField R C

structure BirationalData : Prop where
  uniformPoints_46 : SubfieldCountableCondition_4
  valuationCondition_16 : DualDualConditionExpansionData → ValuationCondition_22
  valuationCondition_13 : DualDualConditionExpansionData → ValuationCondition_22 → AlgebraicIndependentAlgebraMap
  expansionInProof : IntermediateFieldAlgebraicCondition
  exchange : IntermediateFieldAlgebraicCondition_2
  decomposition : MatrixLeadCondition
  inertia : MatrixLeadCondition → AlgebraMapFieldRangeCondition
  subgroupInProof_40 : SubfieldCountableCondition_4 → AlgebraMapFieldRangeCondition → ValuationSubfieldCondition
  derivationCondition_7 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → DerivationCondition_9
  hMap_139 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → AlgebraMapComapCondition
  hMap_133 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → AlgebraMapComapCondition → ComapAlgebraMapCondition_2
  hMap_109 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → AlgebraMapComapCondition → ComapAlgebraMapCondition_2 → SubalgebraIsSmoothPlaceCondition
  dualInProof_4 : DerivationValuationCondition
  elimInProof_77 : DualDualConditionExpansionData → AlgebraMapAdjoinCondition_2
  invariant : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → DerivationValuationCondition → AlgebraMapAdjoinCondition_2 → AddSubmonoidEuclideanSpaceCondition
  hMap_155 : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → IntermediateFieldAlgebraicCondition_2 → GroundNumberFieldCondition_15
  fieldsInProof_3 : GroundNumberFieldCondition_23
  hMap_173 : GroundNumberFieldCondition_23 → GroundNumberFieldCondition_26
  fieldsInProof_4 : FormKerGtLatticeFormData
  hMap_146 : AlgebraicIndependentAlgebraMap → GroundDerivationCondition
  hMap_143 : DualDualConditionExpansionData → SubfieldCountableCondition_4 → SubfieldCountableCondition_6
  fieldsInProof : AdjoinRangeCondition_11
  denInProof_2 : DualDualConditionExpansionData → ValuationCondition_22 → IntermediateFieldValuationCondition
  fieldsInProof_2 : AddValuationCondition_2
  tangent : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → IntermediateFieldAlgebraicCondition_2 → DerivationValuationCondition → SubfieldCountableCondition_6 → AdjoinRangeCondition_11 → IntermediateFieldValuationCondition → AddValuationCondition_2 →
    TangentImpl
  algebraicIndependentGtIdeal : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → IntermediateFieldAlgebraicCondition → ValuationSubfieldCondition → DerivationCondition_9 → SubalgebraIsSmoothPlaceCondition → DerivationValuationCondition → GroundNumberFieldCondition_15 →
    GroundNumberFieldCondition_26 → FormKerGtLatticeFormData → GroundDerivationCondition → SubfieldCountableCondition_6 → TangentImpl → PrimeCharPCondition
  factorialInProof_11 : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → SubalgebraIsSmoothPlaceCondition → DimFunctionFieldCondition
  logFinrank_5 : DualDualConditionExpansionData → TopFormModelCoeffCondition_4
  hMap_205 : DualDualConditionExpansionData → AddSubmonoidEuclideanSpaceCondition → PrimeCharPCondition → DimFunctionFieldCondition → TopFormModelCoeffCondition_4 → SubmonoidConditionCondition_4

theorem BirationalData.isOpenMemTarget (S : BirationalData) (k : DualDualConditionExpansionData) : SubmonoidConditionCondition_4 :=
  have extend : ValuationCondition_22 := S.valuationCondition_16 k
  have algebraicIndependentIdentity : AlgebraicIndependentAlgebraMap := S.valuationCondition_13 k extend
  have basis : AlgebraMapComapCondition := S.hMap_139 k algebraicIndependentIdentity
  have smooth : SubalgebraIsSmoothPlaceCondition := S.hMap_109 k algebraicIndependentIdentity basis (S.hMap_133 k algebraicIndependentIdentity basis)
  have fields : SubfieldCountableCondition_6 := S.hMap_143 k S.uniformPoints_46
  S.hMap_205 k (S.invariant k S.expansionInProof S.dualInProof_4 (S.elimInProof_77 k))
    (S.algebraicIndependentGtIdeal k algebraicIndependentIdentity S.expansionInProof (S.subgroupInProof_40 S.uniformPoints_46 (S.inertia S.decomposition))
      (S.derivationCondition_7 k algebraicIndependentIdentity) smooth S.dualInProof_4 (S.hMap_155 k S.expansionInProof S.exchange)
      (S.hMap_173 S.fieldsInProof_3) S.fieldsInProof_4 (S.hMap_146 algebraicIndependentIdentity) fields
      (S.tangent k S.expansionInProof S.exchange S.dualInProof_4 fields S.fieldsInProof (S.denInProof_2 k extend) S.fieldsInProof_2))
    (S.factorialInProof_11 k algebraicIndependentIdentity smooth) (S.logFinrank_5 k)

end Arithmetic.AbelianHeights.RelativeForm
