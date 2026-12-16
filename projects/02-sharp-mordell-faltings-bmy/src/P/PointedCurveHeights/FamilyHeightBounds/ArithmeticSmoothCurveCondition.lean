import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2
import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas
import P.PointedCurveHeights.FamilyHeightBounds.PairDiscLe

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open NodalFamilyLemmas NodalFamily SmoothCurve.FamilyHeightBounds
open GenusImpl (CoeffCondition_2 LowStepFtopData)
open DiscFormComparison (OrderEncardCondition SubalgebraAbsoluteValueCondition SubalgebraIsIntegralCondition)
open LaurentSeries (derivative)
open scoped LaurentSeries

def sumEqRange {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def ArithmeticSmoothCurveCondition_50 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * sumEqRange y z q = sumEqRange y z p

def RedCoordCondition (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def SubIffFamCondition_2 : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  RedCoordCondition K y k → RedCoordCondition K z n → RedCoordCondition K u n → ArithmeticSmoothCurveCondition_50 K D k y z u

def CoeffConditionAdjoinCondition : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  CoeffCondition_2 k (j y) → CoeffCondition_2 (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    RedCoordCondition K y k ∧ RedCoordCondition K z (k + 1)

def AlgebraMapAdjoinCondition_3 : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → RedCoordCondition F u n → RedCoordCondition F' (ψ u) n

def DerivationMvPolynomialCondition_2 : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def IsIntegralMetricCondition (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, LowStepFtopData {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem existsArithmeticSmoothCurve (h : SubalgebraIsIntegralCondition) : ∃ B ev, IsIntegralMetricCondition B ev := h

def CoeffConditionCondition_3 (k : ℕ) (y : ℂ⸨X⸩) : Prop := CoeffCondition_2 k y ∧ LowStepFtopData {a | ‖a‖ ≤ 1} y

def CoeffAlgebraMapCondition_2 (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), CoeffConditionCondition_3 k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def PerfectFieldIdealCondition : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def CardIooCondition : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  IsIntegralMetricCondition B ev → CoeffConditionCondition_3 k y → CoeffConditionCondition_3 (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = sumEqRange y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def CountableCardCondition : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), IsIntegralMetricCondition B ev → CoeffConditionCondition_3 k y → CoeffConditionCondition_3 (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → CoeffAlgebraMapCondition_2 B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ ArithmeticSmoothCurveCondition_50 ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def FinrankCondition_10 (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def ContinuousOnClosedBallCondition (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, FinrankCondition_10 F τ M z) ∧
  ∀ χ : EmbeddingInProof K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def AlgebraMapAdjoinCondition : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), IsIntegralMetricCondition B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  CoeffConditionCondition_3 k y → CoeffConditionCondition_3 (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → CoeffAlgebraMapCondition_2 B k (Θ s * derivative ℂ (Θ τ) ^ m) → ContinuousOnClosedBallCondition σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def PadicValNatCondition_2 : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F) (σ : E →+* ℂ) (ι : regularOff j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → OrderEncardCondition g (regularOff j) → IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ →
  IsPolarForm m χ (j s * derivative F (j τ) ^ m) → ContinuousOnClosedBallCondition (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def PolynomialTranscendentalCondition_2 : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), NumberFieldIsFunctionFieldCondition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → ContinuousOnClosedBallCondition σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def FieldInfinitePlaceCondition_2 {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} (x : C.Point) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), CoverXIdentityCondition x t →
  (∀ v, WittVectorMvPolynomialCondition x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → ContinuousOnClosedBallCondition σ m M N (s v) t) →
  (∀ v, WittVectorMvPolynomialCondition x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def NumberFieldPairCondition_17 (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split E n) (h : ℝ), P.C.genus = g → P.DiscLe h →
    FieldInfinitePlaceCondition_2 σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def ArithmeticSmoothCurveCondition_62 : Prop := ∀ g n, 0 < g → NumberFieldPairCondition_17 g n

def ArithmeticSmoothCurveCondition_55 : Prop := ∀ n, 2 ≤ n → NumberFieldPairCondition_17 0 n

def FieldCardCondition_3 {E : Type} [Field E] {C : SmoothCurve E} (x : C.Point) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), CoverXIdentityCondition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, WittVectorMvPolynomialCondition x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, FinrankCondition_10 E τ M z) ∧
    ∀ β : ℕ+ → Set E, AevalUniformBoundsCondition β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, AevalUniformBoundsCondition β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def ValuationStrictCondition : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.Point) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  FieldCardCondition_3 x T a b m k M N → FieldInfinitePlaceCondition_2 x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def ValuationBoundNumberFieldCondition : Prop := ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  IsAmple Φ.π Φ.valuationBound_8 → IsPresentation Φ.valuationBound_8 s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.ModelValuationSubringFieldAdjoinData E) (x : φ.C.Point) a b, φ.i x.valuationLtOne_4 ∉ Set.range Φ.z → IsImage (x.1 ≫ φ.i) s a →
      IsImage (x.1 ≫ φ.i) r b → FieldCardCondition_3 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def ProConditionAvoidsCentersCondition_2 : Prop := DualDualConditionExpansionData → SubIffFamCondition_2
def ProConditionAvoidsCentersCondition_3 : Prop := PerfectFieldIdealCondition → CardIooCondition
def ProConditionAvoidsCentersCondition : Prop := CardIooCondition → CountableCardCondition
def ProConditionAvoidsCentersCondition_4 : Prop := DualDualConditionExpansionData → SubIffFamCondition_2 → CoeffConditionAdjoinCondition → AlgebraMapAdjoinCondition_3 → DerivationMvPolynomialCondition_2 → CountableCardCondition → AlgebraMapAdjoinCondition
def ProCondition_2 : Prop := DualDualConditionExpansionData → SubalgebraAbsoluteValueCondition → SubalgebraIsIntegralCondition → MarkedCurves.ValuationSubringSubfieldDerivation.AvoidsCenters → AlgebraMapAdjoinCondition → PadicValNatCondition_2
def ArithmeticSmoothCurveCondition_79 : Prop := DualDualConditionExpansionData → SubalgebraIsIntegralCondition → AlgebraMapAdjoinCondition → PolynomialTranscendentalCondition_2

theorem reducePres_2 (baseIdealMembership : ArithmeticSmoothCurveCondition_62) (lines : ArithmeticSmoothCurveCondition_55) (bound : ValuationStrictCondition) (cells : ValuationBoundNumberFieldCondition) :
    WeilOfDiscs := by
  intro g n hyp Φ ν ν' s r k reduceInProof hk presImpl
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k reduceInProof presImpl
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (baseIdealMembership g n) : NumberFieldPairCondition_17 g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end Arithmetic.SmoothCurve.lamInProof
