import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurveBound

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)

end

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve F)

def submoduleField_3 (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn F m (localRing y)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def CoverXIdentityCondition (x : C.Point) (t : C.field) : Prop := ∀ f, VanishesAt x.valuationLtOne_4 f ↔ ∃ a ∈ localRing x.valuationLtOne_4, f = t * a

def WittVectorMvPolynomialCondition (x : C.Point) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • power F m (D F _ t) ∈ C.submoduleField_3 T m ∧ VanishesAt x.valuationLtOne_4 (s - algebraMap F _ a) ∧ a ≠ 0

def FieldInfinitePlaceCondition [NumberField F] (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  CoverXIdentityCondition x t → (∀ v, WittVectorMvPolynomialCondition x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass σ m (s v) t ≤ 1) →
  (∀ v, WittVectorMvPolynomialCondition x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def IsPullbackSpecCondition {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def CanonicalHeightWith (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point) S,
  finrank ℚ F ≤ r → P.C.genus = g → P.Δ.card = n → P.degree = n → IsPullbackSpecCondition p → p x'.valuationLtOne_4 = P.x.valuationLtOne_4 →
  P.PrimeIsDedekindDomainCondition S → ∀ m : ℕ, 0 < m → FieldInfinitePlaceCondition x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def NumberFieldSmoothCurveCondition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ),
  (∀ x : C.Point, ∃ t, CoverXIdentityCondition x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • power F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • power F m (D F _ t) = s' • power F m (D F _ t') → C.mass σ m s t = C.mass σ m s' t'

def PerfectFieldIsAlgebraicCondition : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve F), (∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsPullbackSpecCondition p) ∧ ∀ (C' : SmoothCurve E)
    (p : C'.X ⟶ C.X), IsPullbackSpecCondition p → C'.genus = C.genus ∧ ∃ e : C.Point → C'.Point,
      (∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4}) ∧ ∀ x j, OrderLocalRingCondition x j → ∃ j', OrderLocalRingCondition (e x) j' ∧
        regularOff j' = MilnorWood.extend (regularOff j) E ∧ ∀ y χ χ', ExpCondition_5 j y χ → (ExpCondition_5 j' (e y) χ' ↔
          ∀ (c : regularOff j) (c' : regularOff j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def NumberFieldSmoothCurveCondition_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point) j (n m : ℕ)
  (y : Fin n → C.Point) (χ : Fin n → regularOff j →ₐ[F] F) (h : ℝ), OrderLocalRingCondition x j → 0 < m →
  (∀ i, ExpCondition_5 j (y i) (χ i)) → (FieldInfinitePlaceCondition x (.range fun i => (y i).valuationLtOne_4) m h ↔ PolarFormsLe m χ h)

def ArithmeticSmoothCurveCondition_31 : Prop := ∀ (g r : ℕ) (a b B : ℝ), (CanonicalHeightWith g 0 r a b B ↔ HeightWith g r a b B) ∧
  ∀ n, CanonicalHeightWith g n r (1 + a) (1 + a) B ↔ PoleHeightAt g n r a B

end Arithmetic.SmoothCurve
