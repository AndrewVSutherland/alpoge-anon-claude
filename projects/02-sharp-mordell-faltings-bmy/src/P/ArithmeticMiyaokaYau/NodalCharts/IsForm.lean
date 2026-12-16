import P.ArithmeticMiyaokaYau.NodalCharts.Tangent

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace NodalFamilyLemmas

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev comapAlgebraMap (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def SchemeStalkClosedPointToCondition (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : comapAlgebraMap t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def specFunctionField (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def IsRegularOnImpl (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ localRing z

def TargetRepCondition (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def AddSubmonoidTotalDegreeCondition (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  comapAlgebraMap p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, Value p f z

end

def SchemeIsIntegralCondition_3 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ localRing z} ∧
  IsOpen {z | IsUnitAt z f} ∧ ∀ z, f ∈ localRing z → (IsUnitAt z f ↔ ¬ VanishesAt z f)) ∧
  (∀ y z : X, z ⤳ y → localRing y ≤ localRing z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ localRing z ∧ (IsUnitAt z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def DerivationValuationCondition : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : localRing (comapAlgebraMap p) →+* L, (∀ f z, Value p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ IsUnitAt (comapAlgebraMap p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, comapAlgebraMap p ∈ U →
    (Value p (X.presheaf.germ U _ h a) z ↔ SchemeStalkClosedPointToCondition p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      comapAlgebraMap (spec σ ≫ p) = comapAlgebraMap p ∧ ∀ f z', Value (spec σ ≫ p) f z' ↔ ∃ z, Value p f z ∧ σ z = z'

def SchemeOpensCondition : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (comapAlgebraMap t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, SchemeStalkClosedPointToCondition t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ comapAlgebraMap t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, SchemeStalkClosedPointToCondition t g z → SchemeStalkClosedPointToCondition (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, comapAlgebraMap t ∈ V →
      (SchemeStalkClosedPointToCondition t (π.appLE V' V h g) z ↔ SchemeStalkClosedPointToCondition (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, SchemeStalkClosedPointToCondition t g (φ g))

def SchemeIsIntegralCondition_9 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), SurjectiveCondition 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, comapAlgebraMap q ∈ U → ∀ᶠ k in 𝒰, comapAlgebraMap (p k) ∈ U) ∧
      ∀ f z, Value q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, Value (p k) f (w k)

def CharZeroAlgebraicClosureCondition : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, comapAlgebraMap p ⤳ y ∧ ∀ f ∈ localRing y, ∃ z ∈ O, Value p f z

def SchemeIsIntegralCondition_10 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, IsRegularOnImpl (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), AevalUniformBoundsCondition β → ∃ i, AddSubmonoidTotalDegreeCondition p (β N) (U i) (S i)

def UniformBoundsAlgebraicNumbers : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  IsRegularOnImpl (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, IsRegularOnImpl U (a j) ∧ TargetRepCondition π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def OpensFunctionFieldCondition_2 : Prop := ∀ (Φ : NodalFamily) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, IsRegularOnImpl (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, IsRegularOnImpl (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), AevalUniformBoundsCondition β → ∃ i, AddSubmonoidTotalDegreeCondition p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), AevalUniformBoundsCondition β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, AddSubmonoidTotalDegreeCondition q (β' N) (U j) (S' i j)

def SubringMatrixCondition_2 : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  comapAlgebraMap (specFunctionField Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ localRing (i z), ∃ f', Value (specFunctionField Y ≫ i) f f' ∧
    f' ∈ localRing z ∧ (IsUnitAt z f' ↔ IsUnitAt (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, comapAlgebraMap p = z → (Value (p ≫ i) f a ↔ Value p f' a)

def SmoothCurveSpecCondition : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F),
    specFunctionField C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ localRing z) ∧
    ∀ (x : C.Point) f a, Value x.1 f a ↔ VanishesAt x.valuationLtOne_4 (f - algebraMap F _ a)

def PerfectFieldSmoothCurveCondition_2 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = specialisesLeLogHeight U → SubalgebraFiniteTypeFiniteTypeQuot B

def NumberFieldSmoothCurveCondition_37 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point) τ,
    CoverXIdentityCondition x τ →
  Transcendental F τ ∧ τ ∈ localRing x.valuationLtOne_4 ∧ ∀ f ∈ localRing x.valuationLtOne_4, ∃ e ∈ localRing x.valuationLtOne_4,
    D F _ f = e • D F _ τ

def SchemeSmoothOfRelativeDimension : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def NumberFieldSmoothCurveCondition_35 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : SmoothCurve F) (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  IsPullbackSpecCondition p → CoeffConditionCondition n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    CoeffConditionCondition n z' G' ∧ supportLogHeight G' = finrank F E * supportLogHeight G

def UltrafilterTendstoAtTopRepData : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (x : C.Point) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → FieldInfinitePlaceCondition x T m h → CoverXIdentityCondition x τ → (Set.range α').Finite →
  (∀ v, WittVectorMvPolynomialCondition x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → embeddingInProof σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, WittVectorMvPolynomialCondition x T m τ (s' v) (α' v) ∧ IsLogarithmic (((N : C.field) * s' v) • power E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def FieldCardCondition_2 {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (x : C.Point) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), CoverXIdentityCondition x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, WittVectorMvPolynomialCondition x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, CardCondition_8 τ M H z) ∧ ∀ β : ℕ+ → Set E, AevalUniformBoundsCondition β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, AevalUniformBoundsCondition β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, SignIdentityWittVectorCondition (β' N) m y.1 z

def NumberFieldSmoothCurveCondition_27 : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.Point) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  FieldCardCondition_2 x a b m k M N H → FieldInfinitePlaceCondition x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def IsHomogeneousEvalCondition {F : Type} [Field F] (C : SmoothCurve F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ formsOn F (localRing y : Set C.field) ↔ s / c y ∈ localRing y

def NumberFieldSmoothCurveCondition_43 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) t c, IsHomogeneousEvalCondition C t c →
  0 < C.genus → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ localRing z) ∧ IsUnitAt y (s / c y ^ m)

def NumberFieldSmoothCurveCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), ∃ t c, IsHomogeneousEvalCondition C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)

end NodalFamilyLemmas

namespace NodalFamily
open NodalFamilyLemmas
variable (Φ : NodalFamily)

abbrev K : Type := Φ.X.functionField

def SubgroupEquivBoxPminData (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def LocalRingCondition_2 (z : Φ.X) : Prop := ∃ f ∈ localRing z, ∃ e, Φ.SubgroupEquivBoxPminData (Φ.c z) f e ∧ IsUnitAt z e

def FunctionFieldCondition (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.LocalRingCondition_2 z

structure cardCharZero where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  isAffineOpen : IsAffineOpen V

def cardCharZero.A {Φ : NodalFamily} (P : Φ.cardCharZero) : Type := Γ(Φ.T, P.V)

def cardCharZero.B {Φ : NodalFamily} (P : Φ.cardCharZero) : Type := Γ(Φ.X, P.U)

instance (P : Φ.cardCharZero) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.cardCharZero) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.cardCharZero) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def cardCharZero.ι {Φ : NodalFamily} (P : Φ.cardCharZero) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure EtaleCoordinates extends Φ.cardCharZero where
  e : Φ.K
  δ : Derivation tocardCharZero.A tocardCharZero.B tocardCharZero.B
  functionFieldInProof_3 : IsDualising δ
  nodal : IsNodal δ
  slope : ∀ a, Φ.SubgroupEquivBoxPminData e (tocardCharZero.ι a) (tocardCharZero.ι (δ a))
  unit : ∀ z ∈ U, IsUnitAt z (e / Φ.c z)

theorem exists_etaleChart (y : Φ.X) : ∃ χ : Φ.EtaleCoordinates, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.chart y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure GenData extends Φ.EtaleCoordinates where
  n : ℕ
  u : Fin n → tocardCharZero.B
  γ : Fin n → Fin n → tocardCharZero.B
  g : Set tocardCharZero.A
  h : tocardCharZero.A → Fin n → tocardCharZero.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.FunctionFieldCondition τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def GenData.submoduleField_2 {Φ : NodalFamily} (P : Φ.GenData) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure ModelValuationSubringFieldAdjoinData (E : Type) [Field E] : Type 1 where
  C : SmoothCurve E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E)

abbrev ModelValuationSubringFieldAdjoinData.q : Spec (.of φ.C.field) ⟶ Φ.X := specFunctionField φ.C.X ≫ φ.i

def ModelValuationSubringFieldAdjoinData.CoordOnFunCondition (P : Φ.cardCharZero) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  comapAlgebraMap φ.q ∈ P.U ∧ (∀ g, SchemeStalkClosedPointToCondition φ.t (V := P.V) g (t g)) ∧ ∀ a, Value φ.q (P.ι a) (ρ a)

def ModelValuationSubringFieldAdjoinData.IsFormImpl (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.SubgroupEquivBoxPminData (Φ.c (comapAlgebraMap φ.q)) f e → Value φ.q f f' →
  Value φ.q e e' → D E φ.C.field f' = e' • ϑ

end NodalFamily

namespace NodalFamilyLemmas
open NodalFamily

def NumberFieldOrderReductionCondition : Prop := ∀ (Φ : NodalFamily) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, IsUnitAt z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → IsUnitAt z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ localRing y, ∃ e ∈ localRing y, Φ.SubgroupEquivBoxPminData (Φ.c y) f e

def IsHomogeneousFilterCondition : Prop := ∀ Φ : NodalFamily, IsOpen {z | Φ.LocalRingCondition_2 z} ∧ IsOpen {τ | Φ.FunctionFieldCondition τ} ∧
  ∀ χ : Φ.EtaleCoordinates, ∀ z ∈ χ.U, Φ.LocalRingCondition_2 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def GenIndexLocRedData : Prop := ∀ Φ : NodalFamily, ∃ (n : ℕ) (P : Fin n → Φ.GenData), ⨆ j, (P j).U = ⊤

def CharZeroCondition_11 (P : ∀ {Φ : NodalFamily} {E : Type} [Field E] [CharZero E], Φ.ModelValuationSubringFieldAdjoinData E → Prop) : Prop :=
  ∀ (Φ : NodalFamily) (E : Type) [Field E] [CharZero E] (φ : Φ.ModelValuationSubringFieldAdjoinData E), P φ

def GeneratesIsAffineOpenCondition : Prop := CharZeroCondition_11 fun {Φ E} _ _ φ => ∀ P : Φ.cardCharZero, (comapAlgebraMap φ.q ∈ P.U → ∃ t ρ, φ.CoordOnFunCondition P t ρ) ∧
  ∀ t ρ, φ.CoordOnFunCondition P t ρ → GeneratesInProof t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = specialisesLeLogHeight (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def FunctionFieldCondition_6 : Prop := CharZeroCondition_11 fun {Φ _} _ _ φ => (∀ z, Φ.LocalRingCondition_2 (φ.i z)) ∧ Φ.FunctionFieldCondition (comapAlgebraMap φ.t)

def IsAlgClosedSubfieldCondition : Prop := CharZeroCondition_11 fun φ => ∃ ϑ, φ.IsFormImpl ϑ

def MvPolynomialElimCondition : Prop := CharZeroCondition_11 fun {Φ E} _ _ φ => ∀ ϑ, φ.IsFormImpl ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  Value φ.q (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q)) κ ∧ (∀ f ∈ localRing z, ∃ e ∈ localRing z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ localRing z, ∃ e, IsUnitAt z e ∧ D E φ.C.field f = (e * κ) • ϑ

def NumberFieldPointCondition_6 : Prop := ∀ (Φ : NodalFamily) (E : Type) [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (x : φ.C.Point),
  ∃ (τ κ : φ.C.field) (l : E), CoverXIdentityCondition x τ ∧ l ≠ 0 ∧ φ.IsFormImpl (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ localRing (φ.i z)) → Value φ.q (η / Φ.c (comapAlgebraMap φ.q) ^ m) η' →
    Value (x.1 ≫ φ.i) (η / Φ.c (comapAlgebraMap (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → WittVectorMvPolynomialCondition x T m τ (η' * κ ^ m) (α * l ^ m)

def OpensSmoothOfRelativeDimension : Prop := ∀ (Φ : NodalFamily) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.FunctionFieldCondition τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def SpecCondition : Prop := ∀ (Φ : NodalFamily) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.FunctionFieldCondition (comapAlgebraMap t) →
  ∃ φ : Φ.ModelValuationSubringFieldAdjoinData E, φ.t = t

def GeneratesTranscendentalCondition : Prop := CharZeroCondition_11 fun {Φ E} _ _ φ => ∀ (P : Φ.cardCharZero) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, SchemeStalkClosedPointToCondition φ.t (V := P.V) g (t g)) → GeneratesInProof t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def BasicOpenCondition : Prop := ∀ (Φ : NodalFamily) (P : Φ.cardCharZero) (g : P.A), SmoothCurvePointCondition Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.FunctionFieldCondition τ) → ProjectiveVarietiesGeneralTypeCase P.B g

def ArithmeticConeCondition {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, IsUnitAt z (c y / c z)

def SchemeIsIntegralCondition_13 (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), ArithmeticConeCondition c →
    IsPresentation c s r k → P c s r k

def MvPolynomialTermMonomialIhaCases : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), ArithmeticConeCondition c → OpensFunctionFieldCondition π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ localRing z) ∧ ∀ z ∈ W i, IsUnitAt z (η i / c z ^ m)

def OpensLocalRingCondition : Prop := SchemeIsIntegralCondition_13 fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ localRing z

def SpecPointsConditionCondition : Prop := SchemeIsIntegralCondition_13 fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), IsImage p s a → IsImage p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → Value p G G' →
    Value p (η / c (comapAlgebraMap p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def NumberFieldFieldCondition_2 : Prop := ∀ (Φ : NodalFamily) (P : Φ.GenData) (n m : ℕ) (N : ℕ+), SmoothCurvePointCondition Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.IsFormImpl (κ • D E _ τ) → CoeffConditionCondition n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, CardCondition_8 τ M (c * (supportLogHeight G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        AevalUniformBoundsCondition β → AddSubmonoidTotalDegreeCondition φ.q (β N) P.U (insert (η / P.e ^ m) P.submoduleField_2) →
          Value φ.q (η / Φ.c (comapAlgebraMap φ.q) ^ m) η' → ∃ z ∈ Z, SignIdentityWittVectorCondition (β (N * N')) m (η' * κ ^ m) z

def NumberFieldPointCondition_7 : Prop := ∀ (Φ : NodalFamily) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  OpensFunctionFieldCondition Φ.π Φ.c → SmoothCurvePointCondition Φ.π → IsPresentation Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (x : φ.C.Point) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, CoeffConditionCondition n z G → IsImage (x.1 ≫ φ.i) s a → IsImage (x.1 ≫ φ.i) r b →
      FieldCardCondition_2 x a b m k M N (c * (supportLogHeight G + finrank ℚ E))

end NodalFamilyLemmas
end Arithmetic.SmoothCurve
