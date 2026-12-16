import P.ArithmeticMiyaokaYau.NodalCharts.ArithmeticConditionCondition
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points
import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure SchemeBranchSmoothCurveIntegralData : Prop extends Scheme.CMFieldPropertiesCentreSmoothCurve where
  aevalEqAlgebraMap : FunctionFieldCurves.CardInjectiveSupportMonomialPrimes
  arithmeticSmoothCurve : PerfectFieldIsAlgebraicCondition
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

theorem SchemeBranchSmoothCurveIntegralData.appIdentity_4 (k : SchemeBranchSmoothCurveIntegralData) : CMFieldPropertiesCentreSmoothCurve_2 := { k, k.toCMFieldPropertiesCentreSmoothCurve with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure SubalgebraFinFiniteTypeIntegralData {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  mvPolynomialEqEval : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  intermediateFieldAlgebraicNumbers : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, SmoothCurve.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def LogImpl (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.HermiteCondition O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def iffLinearIndependentSubmodule (m : ℕ) : Set K := {φ | CoeffEvalCondition d m φ ∧ ∀ O ≠ ⊤, LogImpl d O m φ}

def BijectiveOfRealCondition (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, CoeffEvalCondition d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def UnivRelativeInequalityAtCondition {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, SubalgebraFinFiniteTypeIntegralData d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, SmoothCurve.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def PrimeSubfieldCondition_32 : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), UnivRelativeInequalityAtCondition d B θ

def CardSubmoduleCondition (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), BijectiveOfRealCondition d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → embeddingInProof σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, LogImpl d (tailGt v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def integerNatural {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (matrixDet_10 m (embeddingInProof_2 σ m s t)).toReal

def cardCharZero : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  IsChart f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (restrictImpl C i U h) ∧
    SubalgebraFinFiniteTypeIntegralData d B θ ∧ ∀ a, d (restrictImpl C i U h a) = restrictImpl C i U h (δ a) * θ

def DerivationFieldCondition : Prop := ForModels fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    PrimeSubfieldCondition_32 d ∧ ∀ φ, φ • power E m (D E _ t) ∈ submoduleField C f i m ↔ φ ∈ iffLinearIndependentSubmodule d m

def NumberFieldSmoothCurveCondition_45 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E), 2 ≤ C.genus →
  finrank E (C.submoduleField_3 ∅ 1) = C.genus ∧ ∀ m ≥ 2, finrank E (C.submoduleField_3 ∅ m) = (2 * m - 1) * (C.genus - 1)

def NumberFieldSmoothCurveCondition_47 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (EtaleCoordinatesPrimesCondition_2 C m h ↔ CardSubmoduleCondition d t m h)

def SubalgebraValuationSubringCondition : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, SubalgebraFinFiniteTypeIntegralData d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    LogImpl d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def PrimeSubfieldCondition_3 : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, UnivRelativeInequalityAtCondition d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ iffLinearIndependentSubmodule d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, SubalgebraFinFiniteTypeIntegralData d B θ → φ ∈ iffLinearIndependentSubmodule d m → φ / θ ^ m ∈ B

def ArithmeticSchemeSettingCondition_34 : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), BijectiveOfRealCondition d m s

def ModelSubmoduleCondition : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ d _ m => PrimeSubfieldCondition_32 d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = iffLinearIndependentSubmodule d m ∧ M.FG ∧ ∀ φ, CoeffEvalCondition d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def ValuationSubringSubmoduleCondition_2 : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => PrimeSubfieldCondition_32 d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' iffLinearIndependentSubmodule d m),
    LogImpl d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' iffLinearIndependentSubmodule d m)

def ProjectiveVarietiesCondition_2 : Prop := DerivationTranscendentalCondition fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embeddingInProof_2 σ m s t (fun j => σ (c j)) = embeddingInProof σ m (∑ j, c j • s j) t) ∧
  (∀ c, embeddingInProof_2 (ComplexEmbedding.conjugate σ) m s t (star c) = embeddingInProof_2 σ m s t c) ∧
    (BijectiveOfRealCondition d m s → AevalUniformBoundsCondition m (embeddingInProof_2 σ m s t))

def mvPolynomialInProof_6 : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (IsFunctionFieldImpl L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, LogImpl d (O.comap (algebraMap E L)) m φ → LogImpl d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (BijectiveOfRealCondition d m s → BijectiveOfRealCondition d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      embeddingInProof_2 τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = embeddingInProof_2 (τ.comp (algebraMap E L)) m s t

def AlgebraMapFinrankCondition_3 : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  CardSubmoduleCondition d' (algebraMap K K' t) m (finrank E L * h) → CardSubmoduleCondition d t m h

def SubmoduleAlgebraMapCondition : Prop := NumberFieldDerivationCondition_3 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => PrimeSubfieldCondition_32 d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = iffLinearIndependentSubmodule d m → BijectiveOfRealCondition d m s → (∀ j, s j ∈ M) →
    CardSubmoduleCondition d' (algebraMap K K' t) m (finrank E L * integerNatural M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, CardSubmoduleCondition d' (algebraMap K K' t) m h → finrank E L * integerNatural M m s t ≤ h)

def LiftSpanCondition : Prop := SchemeBranchSmoothCurveIntegralData → Integral
def IntegralCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → cardCharZero
def ArithmeticAbelianHeightsCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → UniformlyEncardCondition
def IntegralCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → cardCharZero → UniformlyEncardCondition → PrimeSubfieldCondition_3 → DerivationFieldCondition
def IntegralCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → cardCharZero → UniformlyEncardCondition → PrimeSubfieldCondition_3 → ModelSubmoduleCondition → DerivationFieldCondition → SectionIdentities
def BoundedDegreeCondition_15 : Prop := SchemeBranchSmoothCurveIntegralData → NumberFieldSmoothCurveCondition_45
def BoundedDegreeCondition_16 : Prop := SchemeBranchSmoothCurveIntegralData → NumberFieldFinitePlaceCondition_24 → NumberFieldSmoothCurveCondition_47
def BoundedDegreeCondition_6 : Prop := SchemeBranchSmoothCurveIntegralData → SubalgebraValuationSubringCondition
def LiftConeConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → NumberFieldFinitePlaceCondition_24 → SubalgebraValuationSubringCondition → PrimeSubfieldCondition_3
def BoundedDegreeMvPolynomialCondition : Prop := SchemeBranchSmoothCurveIntegralData → ArithmeticSchemeSettingCondition_34
def ArithmeticCondition_38 : Prop := SchemeBranchSmoothCurveIntegralData → PrimeSubfieldCondition_3 → ArithmeticSchemeSettingCondition_34 → BoundedDegreeImpl → ModelSubmoduleCondition
def FinrankConditionCutOutInWeight : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringSmoothCurveCondition → IsOpenValuationConditionCondition → ProjectiveVarietiesCondition_2
def MvPolynomialCardCarrierCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → SubalgebraValuationSubringCondition → ModelValuationSubringCondition → PrimeSubfieldCondition_3 → ValuationSubringSubmoduleCondition_2
def MvPolynomialCardCarrierCondition : Prop := SchemeBranchSmoothCurveIntegralData → mvPolynomialInProof_6
def MvPolynomialCardCarrierCondition_2 : Prop := NumberFieldFinitePlaceCondition_24 → ProjectiveVarietiesCondition_2 → mvPolynomialInProof_6 → AlgebraMapFinrankCondition_3
def CardCarrierMvPolynomialCondition : Prop := NumberFieldFinitePlaceCondition_24 → ModelSubmoduleCondition → ValuationSubringSubmoduleCondition_2 → CardCarrier → ProjectiveVarietiesCondition_2 → MatrixDetStarCondition → mvPolynomialInProof_6 → SubmoduleAlgebraMapCondition
def IntegralPointsCondition_5 : Prop := AlgebraMapIdealCondition
def IntegralPointsCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → MvPolynomialElimCondition
def IntegralPointsCondition : Prop := SchemeBranchSmoothCurveIntegralData → EtaleCoordinatesSourceCondition
def IntegralPointsCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → AlgebraMapIdealCondition → SchemeSpecCondition_3 → ValuationSubringIsDiscreteCondition_2
def IntegralPointsCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → cardCharZero → NodeIdentities → PointsImpl → NumberFieldSmoothCurveCondition_25
def IntegralPointsCondition_7 : Prop := SchemeBranchSmoothCurveIntegralData → Integral → cardCharZero → NodeIdentities → PointsImpl → EtaleCoordinatesSourceCondition → ValuationSubringIsDiscreteCondition_2 → NumberFieldSmoothCurveCondition_25 → NumberFieldSmoothCurveCondition_18
def LocConditionCondition_3 : Prop := NodeIdentities → NumberFieldSmoothCurveCondition_18 → LocCondition → MatrixConditionFinrankCondition

end Arithmetic.Parshin.SchemeSetting
