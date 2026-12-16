import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas
import P.PointedCurveHeights.NodalFamilyLemmas.PointedFamily

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open NodalFamilyLemmas NodalFamily MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def finrankEqLogHeight (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, Value q f w}

def OpensCondition_2 (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, comapAlgebraMap q ∈ U ↔ ∀ᶠ k in 𝒰, comapAlgebraMap (p k) ∈ U) ∧ ∀ f w, Value q f (ℓ w) ↔ ∀ᶠ k in 𝒰, Value (p k) f (w k)

def SpecialisesImpl (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, Value p f a → ∃ w, Value q f w ∧ W.valuation (w - algebraMap K L a) < 1

def SubmoduleMatrixMemIncData (Φ : NodalFamily) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (finrankEqLogHeight q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.FunctionFieldCondition (comapAlgebraMap t)

structure SpecValuationSubringSpecIdentityData (Φ : PointedFamily) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  specIdentity : SubmoduleMatrixMemIncData Φ.toNodalFamily (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  specialisesGtElim : ∀ j, SpecialisesImpl q (W j) (p j)
  mem : ∀ j : Fin n, comapAlgebraMap (p j.succ) ∈ Set.range Φ.z

def TranscendentalValuationCondition_2 {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  CoeffConditionCondition N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def ArithmeticSmoothCurveCondition_8 (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  SignIdentityWittVectorCondition b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def UltrafilterSurjectiveCondition_4 (P : ∀ (Φ : NodalFamily) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : NodalFamily) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, SurjectiveCondition 𝒰 e → P Φ 𝒰 e p

def OpensConditionCondition_5 : Prop := UltrafilterSurjectiveCondition_4 fun _ 𝒰 _ _ _ _ e p => ∃ q, OpensCondition_2 𝒰 e p q

def OpensConditionCondition_4 : Prop := UltrafilterSurjectiveCondition_4 fun _ 𝒰 _ _ _ _ e p => ∀ p' q, OpensCondition_2 𝒰 e p q → OpensCondition_2 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def SurjectiveConditionSpecCondition : Prop := UltrafilterSurjectiveCondition_4 fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', SurjectiveCondition 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → OpensCondition_2 𝒰 e p p' →
    OpensCondition_2 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def MonomialOrderBasisCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), finrankEqLogHeight q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def SpecSpecCondition : Prop := ∀ (Φ : NodalFamily) (P : Φ.cardCharZero) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → comapAlgebraMap q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, SchemeStalkClosedPointToCondition t (V := P.V) g (t' g)) ∧ (∀ a, Value q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (finrankEqLogHeight q)

def EtaleCoordinatesUltrafilterCondition : Prop := ∀ (Φ : PointedFamily) (χ : Φ.EtaleCoordinates) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), SurjectiveCondition 𝒰 e → (∀ k, SpecValuationSubringSpecIdentityData Φ (q k) (W k) (p k) ∧
    TranscendentalValuationCondition_2 (W k) N (z k) (G k) (a k) ∧ comapAlgebraMap (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), SpecValuationSubringSpecIdentityData Φ q' W' p' ∧
        TranscendentalValuationCondition_2 W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          OpensCondition_2 𝒰 e (fun k => p k 0) (p' 0)

def CharZeroSpecCondition_2 (P : ∀ (Φ : PointedFamily) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : PointedFamily) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), SpecValuationSubringSpecIdentityData Φ q W p → P Φ q W p

def ValuationSubringAlgebraMapCondition_17 : Prop := CharZeroSpecCondition_2 fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    SpecValuationSubringSpecIdentityData Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def CharZeroSpecCondition : Prop := ∀ (Φ : NodalFamily) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), SubmoduleMatrixMemIncData Φ t q →
    ∃ (φ : Φ.ModelValuationSubringFieldAdjoinData K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def InjectivePointCondition : Prop := CharZeroCondition_11 fun {Φ E} _ _ φ => SubmoduleMatrixMemIncData Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.Point => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.Point,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.Point) W, SpecialisesImpl φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = localRing x.valuationLtOne_4

def SupportMonomialCondition : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.Point) (x' : C'.Point),
    (∀ g, e g ∈ localRing x.valuationLtOne_4 ↔ g ∈ localRing x'.valuationLtOne_4) → x.1 ≫ f.hom = x'.1

def SpecCondition_3 : Prop := CharZeroSpecCondition_2 fun Φ {n K _} _ _ _ _ W _ => Φ.SmoothCurvePointCondition n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, SpecValuationSubringSpecIdentityData Φ q W p ∧ p 0 = x}.Finite

def CharZeroIsAlgClosedCondition_83 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def SubfieldCountableCondition_4 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → CoeffConditionCondition N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def SubfieldMvPolynomialCondition_4 (Φ : PointedFamily) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.SmoothCurvePointCondition n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, TranscendentalValuationCondition_2 W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ finrankEqLogHeight x, IsAlgebraic k α

def IsAlgClosedCondition_5 : Prop := CharZeroSpecCondition_2 fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → SubfieldMvPolynomialCondition_4 Φ W (p 0)

def ArithmeticSmoothCurveCondition_60 : Prop := CharZeroSpecCondition_2 fun Φ _ _ _ _ _ _ _ W p => SubfieldMvPolynomialCondition_4 Φ W (p 0)

def NumberFieldSpecCondition_2 (Φ : PointedFamily) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.SmoothCurvePointCondition n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, SpecValuationSubringSpecIdentityData Φ q W p →
    TranscendentalValuationCondition_2 W N z G a → comapAlgebraMap q ∈ U → Value (p 0) f α →
      logHeight₁ α ≤ c * (supportLogHeight G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def EtaleCoordinatesBasicOpenCondition : Prop := ∀ (Φ : PointedFamily) (χ : Φ.EtaleCoordinates) (u : χ.B), NumberFieldSpecCondition_2 Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def ArithmeticSmoothCurveCondition_47 : Prop := ∀ Φ : PointedFamily, NumberFieldSpecCondition_2 Φ ⊤

def CardCarrierCardConditionCondition (Φ : PointedFamily) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E), φ.C.Point → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (x : φ.C.Point) (y : Fin n → φ.C.Point) H,
  Function.Injective y → φ.i x.valuationLtOne_4 ∉ Set.range Φ.z → (∀ j, φ.i (y j).valuationLtOne_4 ∈ Set.range Φ.z) → 0 ≤ H →
    NumberFieldFieldCondition (insert x (Set.range y)) N H → P φ x H

def ArithmeticCondition_68 : Prop := ∀ (Φ : PointedFamily) (n N : ℕ) (f : Φ.K), Φ.SmoothCurvePointCondition n → ∃ c : ℕ,
  CardCarrierCardConditionCondition Φ n N fun {E} _ _ φ x H => ∀ α, Value (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def CharZeroMvPolynomialCondition_16 : Prop := DerivationCondition_12 fun {A B} _ _ _ δ => IsDualising δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def ValuationBoundLocalRingCondition : Prop := ∀ Φ : PointedFamily, ArithmeticConeCondition Φ.f ∧ ArithmeticConeCondition Φ.valuationBound_8 ∧
  ∀ y, Φ.f y ∈ localRing y ∧ (IsUnitAt y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def EtaleCoordinatesRangeCondition : Prop := ∀ (Φ : PointedFamily) (χ : Φ.EtaleCoordinates) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  IsUnitAt y (χ.ι a / Φ.f y) → IsUnitAt y (χ.ι (χ.δ a))

def OpensIsAffineOpenCondition : Prop := ∀ Φ : PointedFamily, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.GenData) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, IsUnitAt z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, IsUnitAt z ((P j).ι (a j))) ∨ ∀ z ∈ U j, IsUnitAt z ((P j).ι ((P j).δ (a j))))

def SchemeIsIntegralCondition_11 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → ArithmeticConeCondition c → ArithmeticConeCondition f →
  (∀ z ∈ U, s / c z ∈ localRing z ∧ (IsUnitAt z (s / c z) → g / f z ∈ localRing z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ localRing z

def OpensIsAffineOpenCondition_3 : Prop := ∀ (Φ : NodalFamily) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), ArithmeticConeCondition c → ArithmeticConeCondition f →
  IsAmple Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, IsUnitAt z (η i / c z ^ m) ∧ IsUnitAt z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ localRing z ∧ η i / c z ^ m * (f (y i) / f z) ∈ localRing z

def TranscendentalCardCondition : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, CardCondition_8 τ M H z) → (∀ χ : EmbeddingInProof K σ, ∃ z ∈ Z, ArithmeticSmoothCurveCondition_8 {x | ‖χ.1 x‖ ≤ N} m s z) →
      embeddingInProof σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def SubmoduleConditionMatrixCondition_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def FieldCardCondition {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (x : C.Point) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), CoverXIdentityCondition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, WittVectorMvPolynomialCondition x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, CardCondition_8 τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, AevalUniformBoundsCondition β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, AevalUniformBoundsCondition β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, ArithmeticSmoothCurveCondition_8 (β' N) m y.1 z

def NumberFieldSmoothCurveCondition_48 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.Point) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  FieldCardCondition x T a b m k M N H → FieldInfinitePlaceCondition x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def NumberFieldFieldCondition_3 (Φ : NodalFamily) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.IsFormImpl (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, SchemeStalkClosedPointToCondition φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, CardCondition_8 τ M H z) ∧ ∀ β (η : Φ.K) η', AevalUniformBoundsCondition β →
        AddSubmonoidTotalDegreeCondition φ.q (β N) U (S η) → Value φ.q (η / Φ.c (comapAlgebraMap φ.q) ^ m) η' →
          ∃ z ∈ Z, ArithmeticSmoothCurveCondition_8 (β (N * N')) m (η' * κ ^ m) z

def OpensInsertCondition : Prop := ∀ (Φ : NodalFamily) (P : Φ.GenData) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  NumberFieldFieldCondition_3 Φ U (fun η => insert (η / P.e ^ m) P.submoduleField_2) (V := P.V) P.g m

def OpensCondition_5 : Prop := ∀ (Φ : NodalFamily) (P : Φ.GenData) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, IsUnitAt z (P.ι (P.δ a))) →
    NumberFieldFieldCondition_3 Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def OpensIsAffineOpenCondition_2 : Prop := ∀ Φ : PointedFamily, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.GenData), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, NumberFieldFieldCondition_3 Φ.toNodalFamily (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.valuationBound_8 z ^ m * Φ.f z) ∈ localRing z → S η ⊆ localRing z

def ValuationBoundPointsCondition : Prop := ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  IsAmple Φ.π Φ.valuationBound_8 → Φ.SmoothCurvePointCondition n → IsPresentation Φ.valuationBound_8 s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    CardCarrierCardConditionCondition Φ n N₀ fun {E} _ _ φ x H => ∀ a b, IsImage (x.1 ≫ φ.i) s a → IsImage (x.1 ≫ φ.i) r b →
      FieldCardCondition x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end Arithmetic.SmoothCurve.FamilyHeightBounds
