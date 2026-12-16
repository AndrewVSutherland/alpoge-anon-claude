import P.PointedCurveHeights.ExpansionRingsOfCurves.ArithmeticSmoothCurveCondition
import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev EmbeddingInProof (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def embeddingInProof (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : EmbeddingInProof K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def NumberFieldIsFunctionFieldCondition (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], IsFunctionFieldImpl F K → P F K

def PrimeCharPCondition_177 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def AnalyticOnNhdSubfieldCondition : Prop := NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : EmbeddingInProof K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : EmbeddingInProof K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : EmbeddingInProof K σ, χ.1 t = z ∧ χ.1 y ∈ V

def PolynomialMvPolynomialCondition : Prop := NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : EmbeddingInProof K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def TranscendentalEmbeddingCondition : Prop := NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → embeddingInProof σ m s u = embeddingInProof σ m (s * d ^ m) t

def NumberFieldSmoothCurveCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.mass σ m s t = embeddingInProof σ m s t

def ContainsSpecialLinearTopCondition : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (t : K) (m : ℕ), CoeffSubfieldCondition k t →
  (Function.Bijective fun s : K => s • power k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • power k m (D k K t)

def MvPolynomialReflMoveIntegerCases : Prop := PrimeCharPCondition_177 fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def SubalgebraDerivativeCondition : Prop := PrimeCharPCondition_177 fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  HasUnitMass m (regularOff j) (j s * derivative F (j t) ^ m) σ ↔ embeddingInProof σ m s t ≤ 1

def AbsoluteValueSubalgebraCondition : Prop := PrimeCharPCondition_177 fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  IsIntegralForm m (regularOff j) (j s * derivative F (j t) ^ m) v ↔ IsLogarithmic (s • power F m (D F K t)) v

def SubalgebraValuationSubringCondition_2 : Prop := CharZeroDerivationCondition_15 fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), SubalgebraFiniteTypeFiniteTypeQuot A →
  (A : Set K) ⊆ W → ∃ z ∈ A, CoeffSubfieldCondition k z ∧ ∀ (m : ℕ) (s : K),
    s • power k m (D k K z) ∈ pluriformsOn k m (W : Set K) ↔ s ∈ W

def ChartAsIdealCondition : Prop := PrimeCharPCondition_177 fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • power F m (D F K t) ∈ pluriformsOn F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def SubalgebraValuationSubringCondition_3 : Prop := PrimeCharPCondition_177 fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : regularOff j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, IsPolarForm m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power F m (D F K t) ∈ pluriformsOn F m (W : Set K)

def SmoothCurvePointCondition_2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (x : C.Point) j, OrderLocalRingCondition x j →
  (∀ t, CoverXIdentityCondition x t ↔ (j t).order = 1) ∧
    ∀ s a, VanishesAt x.valuationLtOne_4 (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def TranscendentalAlgebraMapCondition : Prop := PerfectFieldIsFunctionFieldCondition_4 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  existsCharZeroIsAlgClosed_2 k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' existsCharZeroIsAlgClosed_2 k φ)

def OrderAlgebraMapCondition : Prop := PerfectFieldIsFunctionFieldCondition_4 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    regularOff j' = MilnorWood.extend (regularOff j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def IsAlgebraicSmoothCurveCondition : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve F) (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsPullbackSpecCondition p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ localRing y ↔ f ∈ localRing (p y)) ∧ (VanishesAt y (i f) ↔ VanishesAt (p y) f)

def PairInjectiveCondition : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (Point.valuationLtOne_4 (C := P.C)) ∧ (P.Δ.card = n ∧ P.degree = n ↔
    ∃ y : Fin n → P.C.Point, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).valuationLtOne_4)

end Arithmetic.SmoothCurve
