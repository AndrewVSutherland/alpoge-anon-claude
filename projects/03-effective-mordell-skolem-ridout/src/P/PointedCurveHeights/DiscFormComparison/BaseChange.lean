import P.PointedCurveHeights.CurvesDiscsAndForms.Extend
import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.DiscFormComparison
open GenusImpl GenusImpl.NormalForms

def OrderEncardCondition {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def ExpAlgebraMapCondition {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  CoeffCondition_2 k y ∧ CoeffCondition_2 (k + 1) z ∧ LowStepFtopData S y ∧ LowStepFtopData S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def SubalgebraAbsoluteValueCondition : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → OrderEncardCondition g A → IsDisc g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    ExpAlgebraMapCondition (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def NumberFieldFinitePlaceCondition_26 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, LowStepFtopData {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ LowStepFtopData {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def NumberFieldSubalgebraCondition_30 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → OrderEncardCondition g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsDisc g w.1 ι μ → IsPluriform m A η →
    IsIntegralForm m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def SubalgebraIsIntegralCondition : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, LowStepFtopData {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def CoeffConditionBallCondition : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), CoeffCondition_2 k y → CoeffCondition_2 (k + 1) z →
  LowStepFtopData {a | ‖a‖ ≤ 1} y → LowStepFtopData {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def ArithmeticLocCondition : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def SubalgebraInfinitePlaceCondition_2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → OrderEncardCondition g A →
  IsDisc g (InfinitePlace.mk σ).1 ι μ → IsPluriform m A η → HasUnitMass m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def primeAlgebraicNumbers : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), OrderEncardCondition g A → OrderEncardCondition g (extend A E) ∧
    (HeightLe g A h → HeightLe g (extend A E) (finrank F E * h))

def NumberFieldSubalgebraCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → OrderEncardCondition g A → HeightLe g A h → FormsLe m A (m * (h + 4 * finrank ℚ F))

def ArithmeticCondition_605 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → PointHeightAt g r ε B → NumberFieldFinrankCondition_72 g r ε (B + 4 * r)

def ArithmeticCondition_446 : Prop := TopIntSmulSubData → SubalgebraAbsoluteValueCondition

def ArithmeticCondition_423 : Prop := SubalgebraAbsoluteValueCondition → NumberFieldFinitePlaceCondition_26 → NumberFieldSubalgebraCondition_30

def ArithmeticCondition_384 : Prop := SubalgebraAbsoluteValueCondition → SubalgebraIsIntegralCondition → CoeffConditionBallCondition → ArithmeticLocCondition → SubalgebraInfinitePlaceCondition_2

def BaseChangeCondition : Prop := TopIntSmulSubData → primeAlgebraicNumbers → BaseChange

def ArithmeticCondition_488 : Prop := NumberFieldSubalgebraCondition_30 → SubalgebraInfinitePlaceCondition_2 → primeAlgebraicNumbers → NumberFieldSubalgebraCondition_11

def BaseChangeCondition_2 : Prop := BaseChange → NumberFieldSubalgebraCondition_11 → ArithmeticCondition_605

structure BirationalData : Prop where
  baseChangeInProof_3 : NumberFieldFinitePlaceCondition_26
  convergent : SubalgebraIsIntegralCondition
  baseChangeInProof : CoeffConditionBallCondition
  meanInProof : ArithmeticLocCondition
  maximalIdealEqLog : primeAlgebraicNumbers
  pull : ArithmeticCondition_446
  arithmeticCondition_130 : ArithmeticCondition_423
  arithmeticCondition_83 : ArithmeticCondition_384
  baseChange : BaseChangeCondition
  submoduleSubfield_17 : ArithmeticCondition_488
  baseChangeInProof_4 : BaseChangeCondition_2

theorem BirationalData.top (s : BirationalData) (c : TopIntSmulSubData) :
    ArithmeticCondition_605 := by
  have pull := s.pull c
  have arithmeticCondition_130 := s.arithmeticCondition_130 pull s.baseChangeInProof_3
  have arithmeticCondition_83 := s.arithmeticCondition_83 pull s.convergent s.baseChangeInProof s.meanInProof
  have baseChange := s.baseChange c s.maximalIdealEqLog
  have submoduleSubfield_17 := s.submoduleSubfield_17 arithmeticCondition_130 arithmeticCondition_83 s.maximalIdealEqLog
  have baseChangeInProof_4 := s.baseChangeInProof_4 baseChange submoduleSubfield_17
  exact baseChangeInProof_4

end Arithmetic.MilnorWood.DiscFormComparison
