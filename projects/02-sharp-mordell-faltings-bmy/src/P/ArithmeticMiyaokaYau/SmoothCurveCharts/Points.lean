import P.ArithmeticMiyaokaYau.NodalCharts.IsModel
import P.ArithmeticMiyaokaYau.NodalCharts.IsForm

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure CMFieldPropertiesCentreSmoothCurve_2 : Prop where
  uniformMordellCountSharpEqRoot : FunctionFieldGenusAndPoints
  centre : SmoothCurve.AlgebraMapCondition_3
  sections : SmoothCurve.PrimeSubfieldCondition_3
  fieldInProof_4 : SmoothCurveFieldCondition
  fieldInProof_3 : NumberFieldSmoothCurveCondition_9
  fieldInProof_6 : TranscendentalEmbeddingCondition
  powers : ContainsSpecialLinearTopCondition
  fieldInProof_5 : SubalgebraValuationSubringCondition_2
  mvPolynomialInProof_17 : EvenLatticeCondition
  standard : TranscendentalElimConditionCondition
  fieldInProof_7 : SubringIsDedekindDomainCondition
  fieldInProof : IsPushoutIsFunctionFieldCondition
  rank : NodalFamilyLemmas.ComplexCarrier
  cramer : NodalFamilyLemmas.MatrixMvPolynomialCondition_2
  fieldInProof_8 : NodalFamilyLemmas.DerivationConditionFiniteType
  maximalIdealEqLog : primeAlgebraicNumbers
  subgroupInProof_28 : NumberFieldHeightOneSpectrum
  branch : SmoothCurve.AnalyticOnNhdSubfieldCondition
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  integralInProof_30 : TranscendentalAlgebraMapCondition
  integralInProof_15 : NodalFamilyLemmas.TranscendentalMeasurableCondition
  embed : NodalFamilyLemmas.IntermediateFieldModelCondition
  integralInProof_18 : NodalFamilyLemmas.DerivationConditionIdealCondition
  integralInProof_5 : PresentationDerivationCondition_2
  integralInProof_3 : NodalFamilyLemmas.SchemeIsIntegralCondition_3
  dualInProof_4 : NodalFamilyLemmas.DerivationValuationCondition
  integralInProof_17 : NodalFamilyLemmas.SchemeOpensCondition
  restrict : NodalFamilyLemmas.SubringMatrixCondition_2
  evalInl : NodalFamilyLemmas.SmoothCurveSpecCondition
  integralInProof_16 : NodalFamilyLemmas.PerfectFieldSmoothCurveCondition_2

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def embeddingInProof_2 (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def tailGt (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def matrixDet_10 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure AevalUniformBoundsCondition (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def DerivationTranscendentalCondition (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := NumberFieldIsFunctionFieldCondition fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def NumberFieldDerivationCondition_3 (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def NumberFieldIsDedekindDomainCondition_4 (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : SmoothCurve E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : SmoothCurve E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    IsModel C f i → P C f i

def Integral : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (constants f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = restrictImpl C i U h a) ∧ (∀ x φ, e φ ∈ localRing x ↔ φ ∈ localRing (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def UniformlyEncardCondition : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, SmoothCurve.Over A W → ∃ j, ∀ h a, restrictImpl C i (U (y j)) h a ∈ W

def IntegralPointsImpl : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → integral C a σ m s t c = a * embeddingInProof_2 σ m s t c

def NumberFieldFinitePlaceCondition_24 : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ tailGt v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, tailGt v = O

def ModelValuationSubringCondition : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def CardCarrier : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (tailGt v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (tailGt v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def ModelValuationSubringCondition_3 : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    wedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def ValuationSubringSmoothCurveCondition : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  SmoothCurve.Over E W → φ • power E m (D E K t) ∈ pluriformsOn E m (W : Set K)) → embeddingInProof σ m φ t < ⊤

def IsOpenValuationConditionCondition : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embeddingInProof_2 σ m s t (fun j => σ (c j)) = embeddingInProof σ m (∑ j, c j • s j) t) ∧
  (∀ c, embeddingInProof_2 (ComplexEmbedding.conjugate σ) m s t (star c) = embeddingInProof_2 σ m s t c) ∧
    (LinearIndependent E s → (∀ j, embeddingInProof σ m (s j) t < ⊤) → AevalUniformBoundsCondition m (embeddingInProof_2 σ m s t))

def MatrixDetStarCondition : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → AevalUniformBoundsCondition m N → 0 < matrixDet_10 m N ∧ matrixDet_10 m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → matrixDet_10 m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * matrixDet_10 m N) ∧
  matrixDet_10 m (fun c => N (star c)) = matrixDet_10 m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (matrixDet_10 m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (matrixDet_10 m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def BoundedDegreeImpl : Prop := NumberFieldIsFunctionFieldCondition fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, SmoothCurve.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def IdealEtaleCondition {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : NodeRing b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def NumberFieldFinitePlaceCondition_44 (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → IsNodal δ → P A δ q

def AlgebraMapIdealCondition : Prop := NumberFieldFinitePlaceCondition_44 fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → IdealEtaleCondition q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def MvPolynomialElimCondition : Prop := NumberFieldFinitePlaceCondition_44 fun A {_ B} _ _ _ _ _ δ q => IsDualising δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, IdealEtaleCondition q (π ^ m)

def SchemeSpecCondition_3 : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (IsNode f y b ↔ IdealEtaleCondition (hU.primeIdealOf y).asIdeal b)

def EtaleCoordinatesSourceCondition : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), IsNodalChart f U θ →
  IsNodalChart f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, IsUnitAt y c ∧ θ = c • θ'

def StalkMapFormallySmoothCondition : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, IsChart f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def PointsImpl : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), NodalFamilyLemmas.comapAlgebraMap o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (NodalFamilyLemmas.comapAlgebraMap p)).hom.FormallySmooth} ↪
    Node f P.asIdeal, ∀ p, NodalFamilyLemmas.comapAlgebraMap (e p).1.1 = NodalFamilyLemmas.comapAlgebraMap p.1

def LocCondition : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), IsStable C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (Local l))) (j : C.X ⟶ 𝒴)
      (e : Node f l.asIdeal ↪ Node g (IsLocalRing.maximalIdeal _)), IsStable C g j ∧ ∀ q, (e q).1.2 = q.1.2

def CardCarrierBoundedDegreeCondition : Prop := NumberFieldFinitePlaceCondition_24
def GroundCoreConditionCondition : Prop := CMFieldPropertiesCentreSmoothCurve_2 → NumberFieldFinitePlaceCondition_24 → ModelValuationSubringCondition
def CardCarrierCondition_2 : Prop := NumberFieldFinitePlaceCondition_24 → CardCarrier
def DualMatrixConditionCondition : Prop := NumberFieldFinitePlaceCondition_24 → CardCarrier → ModelValuationSubringCondition_3
def BoundedDegreeCondition_4 : Prop := CMFieldPropertiesCentreSmoothCurve_2 → BoundedDegreeImpl
def IntegralPointsIntegralCondition_3 : Prop := MatrixDetStarCondition
def IntegralPointsIntegralCondition_4 : Prop := CMFieldPropertiesCentreSmoothCurve_2 → ValuationSubringSmoothCurveCondition
def IntegralPointsIntegralCondition : Prop := CMFieldPropertiesCentreSmoothCurve_2 → IsOpenValuationConditionCondition
def IntegralPointsIntegralCondition_2 : Prop := CMFieldPropertiesCentreSmoothCurve_2 → IntegralPointsImpl
def IntegralPointsCondition_6 : Prop := SchemeSpecCondition_3
def IntegralPointsCondition_8 : Prop := CMFieldPropertiesCentreSmoothCurve_2 → Integral → StalkMapFormallySmoothCondition
def ArithmeticSmoothCurveCondition_9 : Prop := CMFieldPropertiesCentreSmoothCurve_2 → Integral → StalkMapFormallySmoothCondition → AlgebraMapIdealCondition → MvPolynomialElimCondition → SchemeSpecCondition_3 → NodeIdentities
def PointsSpanCondition : Prop := CMFieldPropertiesCentreSmoothCurve_2 → Integral → NodeIdentities → PointsImpl
def LocConditionCondition : Prop := CMFieldPropertiesCentreSmoothCurve_2 → Integral → StalkMapFormallySmoothCondition → EtaleCoordinatesSourceCondition → LocCondition

end Arithmetic.Parshin.SchemeSetting
