import P.PointedCurveHeights.FunctionFieldModels.Generate

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure ArithmeticOrderCarrier (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (existsCharZeroIsAlgClosed_2 R φ)) ⟶ X
  b : Spec (.of (existsCharZeroIsAlgClosed_2 R φ⁻¹)) ⟶ X
  isOpenImmersion : IsOpenImmersion a
  isOpenImmersion_2 : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  wittVectorSingleLe : a ≫ t = spec (algebraMap R _)
  hSpecIdentity : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := existsCharZeroIsAlgClosed_2 R φ))).toRingHom) a b

def AlgebraMapCondition_3 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, constants t a ∈ W) → ∃! x : X, DominatesImpl W (localRing x)

def PrimeSubfieldCondition_3 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, constants t a ∈ specialisesLeLogHeight U) ∧ (∀ f, f ∈ specialisesLeLogHeight U ↔ ∀ x ∈ U, f ∈ localRing x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ localRing x, ∃ s ∈ specialisesLeLogHeight U, s ≠ 0 ∧ s⁻¹ ∈ localRing x ∧ s * f ∈ specialisesLeLogHeight U) ∧
      ∀ W : ValuationSubring X.functionField, specialisesLeLogHeight U ⊆ W → ∃ x ∈ U, DominatesImpl W (localRing x))

def EtaleChart : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (constants t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' specialisesLeLogHeight U ∧ CommGroupTopologicalSpaceOpenData B z

def NumberFieldEqnConditionCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (constants t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), UnivRelativeInequalityAtCondition 𝒜

def AlgebraicNumbersDerivationCondition (P : ∀ {F : Type} [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def IsOpenImmersionIsIntegralCondition : Prop := AlgebraicNumbersDerivationCondition fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (constants t a) = algebraMap F C.field a

def SmoothOfRelativeDimensionCondition : Prop := AlgebraicNumbersDerivationCondition fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def SmoothCurveFieldCondition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F), TranscendentalFiniteDimensional F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = localRing x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def SmoothCurveFieldCondition_2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def AlgOfSizeQuotOfSizeCondition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F),
  ∃ e : C.Point ≃ maximalIdealEqLog F C.field, ∀ x, (e x).1.toSubring = localRing x.valuationLtOne_4

def PerfectFieldSmoothCurveCondition_5 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (U V : C.X.Opens), C.ChartMvPolynomialChartAtSourceData U V →
  ∃ A B : Subalgebra F C.field, ElimCondition_2 A B ∧ C.submoduleField_2 U = A.toSubmodule ∧ C.submoduleField_2 V = B.toSubmodule ∧
    C.submoduleField_2 (U ⊓ V) = (A ⊔ B).toSubmodule

def SpaceAnalyticAtCondition : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def LocalizationAwayCarrier : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ existsCharZeroIsAlgClosed_2 R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := existsCharZeroIsAlgClosed_2 R φ) (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := existsCharZeroIsAlgClosed_2 R φ) (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom)

def MaxCandidateOrderCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (ArithmeticOrderCarrier R φ)

def IsSeparatedCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ArithmeticOrderCarrier R φ), IsSeparated G.t

def AdjoinIntegralClosureCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : ArithmeticOrderCarrier R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (existsCharZeroIsAlgClosed_2 R ψ)) → Smooth G.t)

def ValuationSubringIsPullbackCondition : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : ArithmeticOrderCarrier O φ), φ ≠ 0 → ∃ (G' : ArithmeticOrderCarrier F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def PerfectFieldIsFunctionFieldCondition_3 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : ArithmeticOrderCarrier F φ),
  IsFunctionFieldImpl F K → Transcendental F φ → GeometricallyIntegral G.t

def PerfectFieldIsFunctionFieldCondition_2 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : ArithmeticOrderCarrier F φ),
  IsFunctionFieldImpl F K → Transcendental F φ → ∃ (C : SmoothCurve F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.ChartMvPolynomialChartAtSourceData U V

def ArithmeticSmoothCurveCondition_6 : Prop := ∀ (g r : ℕ) (ε B : ℝ), NumberFieldSmoothCurveCondition_46 g r ε B ↔ NumberFieldFinitePlaceCondition_25 g r ε B

def WittVectorData : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → SmoothCurve F), n ≤ Nat.card ι ∧ ∀ (C' : SmoothCurve F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.SmoothCurveCondition (C j)

end Arithmetic.SmoothCurve
