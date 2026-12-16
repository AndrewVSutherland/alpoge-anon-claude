import P.ArithmeticMiyaokaYau.NodalCharts.Ext
import P.ArithmeticMiyaokaYau.NodalCharts.IsForm

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure CMFieldPropertiesCentreSmoothCurve : Prop where
  uniformMordellCountSharpEqRoot : FunctionFieldGenusAndPoints
  centre : SmoothCurve.AlgebraMapCondition_3
  sections : PrimeSubfieldCondition_3
  fieldInProof_10 : IsOpenImmersionIsIntegralCondition
  fieldInProof_12 : SmoothOfRelativeDimensionCondition
  fieldInProof_4 : SmoothCurveFieldCondition
  fieldInProof_2 : IsAlgebraicSmoothCurveCondition
  fieldInProof_3 : NumberFieldSmoothCurveCondition_9
  fieldInProof_6 : TranscendentalEmbeddingCondition
  powers : ContainsSpecialLinearTopCondition
  fieldInProof_5 : SubalgebraValuationSubringCondition_2
  mvPolynomialInProof_17 : EvenLatticeCondition
  standard : TranscendentalElimConditionCondition
  fieldInProof_7 : SubringIsDedekindDomainCondition
  fieldInProof : IsPushoutIsFunctionFieldCondition
  intermediateFieldInProof_39 : AdjoinRangeCondition_2
  rank : NodalFamilyLemmas.ComplexCarrier
  cramer : NodalFamilyLemmas.MatrixMvPolynomialCondition_2
  smoothEtaleChart : NodalFamilyLemmas.SmoothEtaleChart
  fieldInProof_8 : NodalFamilyLemmas.DerivationConditionFiniteType

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def HermiteCondition (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure IsHomogeneousPtsSubringGenData (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  mvPolynomialEqEval : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  intermediateFieldAlgebraicNumbers : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def AevalNormCondition (h : Fin n → K) : Prop :=
  ∀ W, HermiteCondition O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure UnivRelativeInequalityAtCondition (ν : ℕ) : Prop where
  patch : ∀ i, IsHomogeneousPtsSubringGenData O d (B i) (θ i)
  cover : ∀ W, HermiteCondition O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ AevalNormCondition O d B θ ch (∑ k, a k • h k)

def CoeffEvalCondition (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, SmoothCurve.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def BijectiveOfRealCondition (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def PerfectFieldOrderCondition (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def FrameDerivationCondition_4 (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F AlgebraicClosureCarrier]
    [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] (_ : Frame AlgebraicClosureCarrier K), Derivation F K₀ K₀ → Prop) : Prop :=
  NumberFieldIsFunctionFieldCondition fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) (d : Derivation F K₀ K₀),
    adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def UnitIsUnitPosEuclideanDomainData : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def DerivationFiniteTypeCondition : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → IsNodal δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def IsDomainDerivationCondition : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def PerfectFieldENatCondition : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def AlgebraicNumbersGenusCondition : Prop := PerfectFieldOrderCondition fun {F K} _ _ _ _ O d => ∀ B θ, IsHomogeneousPtsSubringGenData O d B θ →
  (∃ W : ValuationSubring K, HermiteCondition O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def ModelSubmoduleCondition : Prop := PerfectFieldOrderCondition fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, UnivRelativeInequalityAtCondition O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, BijectiveOfRealCondition O d B θ w G

def SubgroupSubalgebraCondition : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def ProjectivizationInfiniteCondition : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def ClosedImpl : Prop := PerfectFieldOrderCondition fun {_ K} _ _ _ _ O d => ∀ B θ, IsHomogeneousPtsSubringGenData O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, HermiteCondition O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def ModelValuationSubringFieldAdjoinData : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ localRing x ↔ f ∈ localRing (i x)) ∧
      ∀ y, (∀ a : O, (constants t a)⁻¹ ∈ localRing y) → y ∈ Set.range i

def SmoothCurveValuationSubringCondition_2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (constants t a) = algebraMap F C.field a) → (∀ x f, e f ∈ localRing x ↔ f ∈ localRing (i x)) →
  (∀ y, (∀ a : O, (constants t a)⁻¹ ∈ localRing y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' specialisesLeLogHeight U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, SmoothCurve.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, SmoothCurve.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def GenData : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart t U θ → ∃ B θ', IsHomogeneousPtsSubringGenData O d B θ' ∧ (B : Set C.field) = e '' specialisesLeLogHeight U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ specialisesLeLogHeight U, IsUnitAt y (e.symm (d (e b) / θ'))

def MatrixLinearIndependentCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → SchemeIsIntegralCondition_2 C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), UnivRelativeInequalityAtCondition O d B θ ch ν

def NumberFieldSmoothCurveCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F), O ≠ ⊤ →
  C.GrpOverCondition O → SchemeIsIntegralCondition_2 C O 0

def NumberFieldSmoothCurveCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • power F m (D F _ t) ∈ C.submoduleField_3 ∅ m ↔ CoeffEvalCondition d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.forms ↔ CoeffEvalCondition d 1 φ) ∧
    ∀ (m : ℕ) φ v, IsLogarithmic (φ • power F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def GroundNumberFieldCondition : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent AlgebraicClosureCarrier (algebraMap K₀ K ∘ e)

def AlgebraMapCondition_15 : Prop := FrameDerivationCondition_4 fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  CoeffEvalCondition d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def SubmoduleSpanCondition_13 : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' {φ | CoeffEvalCondition d w φ}) ∧ finrank AlgebraicClosureCarrier (X.R 1 0) = genusImpl AlgebraicClosureCarrier K ∧
    (2 ≤ w → 2 ≤ genusImpl AlgebraicClosureCarrier K → ∃ e : Fin (dim (genusImpl AlgebraicClosureCarrier K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ Submodule.span F (.range e))

def SubfieldValuationSubringCondition : Prop := ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue AlgebraicClosureCarrier ℝ), adjoin AlgebraicClosureCarrier (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap AlgebraicClosureCarrier K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, AlgebraMapIntermediateFieldCondition V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def ValuationSubringAbsoluteValue : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, IsHomogeneousPtsSubringGenData O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), BijectiveOfRealCondition O d B θ w G →
  ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → AlgebraicClosureCarrier) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, AlgebraMapIntermediateFieldCondition V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def FinitePlaceValuationSubringCondition : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : ComputableIrreducibleCondition F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.RationalPointInProof F y ↔ y ∈ Set.range (algebraMap K₀ K)) → UnivRelativeInequalityAtCondition O d B θ ch ν → DimSubmoduleCondition C X (genusImpl AlgebraicClosureCarrier K) l ν

def PolynomialAlgebraMapCondition_3 : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial AlgebraicClosureCarrier), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) p =
    Algebra.trace AlgebraicClosureCarrier⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      embeddingInProof (σ.comp (algebraMap F AlgebraicClosureCarrier)) m φ t

def AlgebraMapRationalPointCondition : Prop := FrameDerivationCondition_4 fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F AlgebraicClosureCarrier] (n : ℕ)
  (C : ComputableIrreducibleCondition F K n) (σ : AlgebraicClosureCarrier →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.RationalPointInProof F y → y ∈ Set.range (algebraMap K₁ K)) → embeddingInProof (σ.comp (algebraMap E AlgebraicClosureCarrier)) m φ t ≤ 1 →
    FramePolynomialCondition C X σ m (algebraMap K₁ K φ)

def MvPolynomialFinrankCondition : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), CoeffConditionCondition n z G →
  ∃ C : ComputableIrreducibleCondition F K n, finrank ℚ F * C.H ≤ supportLogHeight G ∧ 0 ≤ C.H ∧ (∀ y, C.RationalPointInProof F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E AlgebraicClosureCarrier], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap AlgebraicClosureCarrier K (up a)), C.RationalPointInProof E y

def NumberFieldSmoothCurveCondition_15 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • power E m (D E _ t) = (s * c) • power E m (D E _ t') ∧ ∀ σ, C.mass σ m s t = embeddingInProof σ m (s * c) t'

def TowerConstantsImpl : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), IsFunctionFieldImpl F K₀ → IsFunctionFieldImpl E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F AlgebraicClosureCarrier) (_ : Algebra E AlgebraicClosureCarrier) (_ : Algebra AlgebraicClosureCarrier K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F AlgebraicClosureCarrier K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E AlgebraicClosureCarrier K) (_ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K)
    (X : Frame AlgebraicClosureCarrier K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def ClosedCondition_7 : Prop := UnitIsUnitPosEuclideanDomainData
def ClosedCondition_15 : Prop := CMFieldPropertiesCentreSmoothCurve → DerivationFiniteTypeCondition
def ClosedCondition_10 : Prop := CMFieldPropertiesCentreSmoothCurve → IsDomainDerivationCondition
def ClosedCondition_8 : Prop := PerfectFieldENatCondition
def ArithmeticVariantsCondition_8 : Prop := CMFieldPropertiesCentreSmoothCurve → UnitIsUnitPosEuclideanDomainData → AlgebraicNumbersGenusCondition
def ArithmeticCondition_38 : Prop := UnitIsUnitPosEuclideanDomainData → AlgebraicNumbersGenusCondition → ModelSubmoduleCondition
def ClosedCondition_9 : Prop := SubgroupSubalgebraCondition
def ClosedCondition_12 : Prop := ProjectivizationInfiniteCondition
def ClosedCondition_4 : Prop := UnitIsUnitPosEuclideanDomainData → ProjectivizationInfiniteCondition → ClosedImpl
def TowerConstantsCondition : Prop := ModelValuationSubringFieldAdjoinData
def GenDataGermConditionCondition_2 : Prop := CMFieldPropertiesCentreSmoothCurve → SmoothCurveValuationSubringCondition_2
def GenDataGermConditionCondition : Prop := CMFieldPropertiesCentreSmoothCurve → UnitIsUnitPosEuclideanDomainData → DerivationFiniteTypeCondition → IsDomainDerivationCondition → ModelValuationSubringFieldAdjoinData → SmoothCurveValuationSubringCondition_2 → GenData
def GermCondition : Prop := CMFieldPropertiesCentreSmoothCurve → UnitIsUnitPosEuclideanDomainData → PerfectFieldENatCondition → GenData → MatrixLinearIndependentCondition
def ClosedConditionCondition_4 : Prop := CMFieldPropertiesCentreSmoothCurve → UnitIsUnitPosEuclideanDomainData → NumberFieldSmoothCurveCondition_5
def ClosedCondition_6 : Prop := CMFieldPropertiesCentreSmoothCurve → NumberFieldSmoothCurveCondition_11
def ClosedCondition_13 : Prop := CMFieldPropertiesCentreSmoothCurve → GroundNumberFieldCondition
def ClosedCondition_16 : Prop := CardInjectiveSupportMonomialPrimes → CMFieldPropertiesCentreSmoothCurve → AlgebraMapCondition_15
def ClosedCondition_14 : Prop := CardInjectiveSupportMonomialPrimes → GroundNumberFieldCondition → AlgebraMapCondition_15 → SubmoduleSpanCondition_13
def ClosedCondition_5 : Prop := SubfieldValuationSubringCondition
def ClosedCondition_11 : Prop := UnitIsUnitPosEuclideanDomainData → ProjectivizationInfiniteCondition → GroundNumberFieldCondition → SubfieldValuationSubringCondition → ValuationSubringAbsoluteValue
def ClosedTowerConstantsCondition : Prop := UnitIsUnitPosEuclideanDomainData → ModelSubmoduleCondition → SubgroupSubalgebraCondition → ClosedImpl → SubmoduleSpanCondition_13 → ValuationSubringAbsoluteValue → FinitePlaceValuationSubringCondition
def TowerConstantsCondition_6 : Prop := CMFieldPropertiesCentreSmoothCurve → PolynomialAlgebraMapCondition_3
def TowerConstantsCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → CMFieldPropertiesCentreSmoothCurve → PolynomialAlgebraMapCondition_3 → AlgebraMapRationalPointCondition
def TowerConstantsCondition_7 : Prop := GroundNumberFieldCondition → MvPolynomialFinrankCondition
def TowerConstantsCondition_3 : Prop := CMFieldPropertiesCentreSmoothCurve → NumberFieldSmoothCurveCondition_15
def TowerConstantsFinrankCondition : Prop := CardInjectiveSupportMonomialPrimes → CMFieldPropertiesCentreSmoothCurve → TowerConstantsImpl
def ArithmeticAllDegreesFormCondition_14 : Prop := CMFieldPropertiesCentreSmoothCurve → MatrixLinearIndependentCondition → NumberFieldSmoothCurveCondition_5 → NumberFieldSmoothCurveCondition_11 → GroundNumberFieldCondition → SubmoduleSpanCondition_13 → FinitePlaceValuationSubringCondition → AlgebraMapRationalPointCondition → MvPolynomialFinrankCondition →
  NumberFieldSmoothCurveCondition_15 → TowerConstantsImpl → (∀ g, 2 ≤ g → NumberFieldSmoothCurveCondition g) → NumberFieldWeierstrassCurveCondition_5 → NumberFieldSmoothCurveCondition_6

end Arithmetic.Parshin.Scheme
