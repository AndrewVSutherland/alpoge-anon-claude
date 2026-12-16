import P.PointedCurveHeights.CurvesDiscsAndForms.NumberFieldFinitePlaceCondition
import P.PointedCurveHeights.DiscFormComparison.BaseChange
import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms
open DiscFormComparison (OrderEncardCondition)
open CoversAndRothBounds (NumberFieldFinitePlaceCondition)

def ValuationSubringAlgebraMapCondition {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def PerfectFieldOrderCondition (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), AlgebraMapRangeCondition k K g →
    (∃ t, (j t).order = 1) → P g j

def ValuationSubringIdealCondition_2 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ submoduleInProof_58 k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ submoduleInProof_58 k φ m

def NumberFieldPlaceCondition : Prop := PerfectFieldOrderCondition fun {k K} _ _ _ _ j => (∀ y, y ∈ regularOff j ↔ ∃ f, ValuationSubringAlgebraMapCondition j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def OrderCondition_3 : Prop := PerfectFieldOrderCondition fun _ j => ∃ y, ValuationSubringAlgebraMapCondition j y ∧ (j y).order < 0

def IsIntegrallyClosedCondition : Prop := PerfectFieldOrderCondition fun g j => OrderEncardCondition g (regularOff j) ∧ IsIntegrallyClosed (regularOff j) ∧
  ∀ f, ∃ c ≠ 0, ValuationSubringAlgebraMapCondition j c ∧ ValuationSubringAlgebraMapCondition j (c * f)

def NumberFieldHeightOneSpectrum : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : MvPolynomialPolynomialConstBallData k g), C.IsAdmissibleImpl →
  IsIntegrallyClosed C.ring → C.IsAlgClosedCondition fun _ : Unit => 1

structure NumberFieldFinrankCondition (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [largeImpl : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  gEqInl : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  genusImpl : AlgebraMapRangeCondition F K g ∧ AlgebraMapRangeCondition κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] NumberFieldFinrankCondition.small NumberFieldFinrankCondition.largeImpl NumberFieldFinrankCondition.algebra

def NumberFieldCondition_51 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, NumberFieldFinrankCondition F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : NumberFieldFinrankCondition F K g), P D

def RegularImpl : Prop := NumberFieldCondition_51 fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def ModelSubmoduleCondition_2 : Prop := NumberFieldCondition_51 fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def ValuationSubringFintyCondition : Prop := NumberFieldCondition_51 fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def NumberFieldFinrankCondition.OrderCoeffCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : NumberFieldFinrankCondition F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def IsIntegralAdjoinCondition : Prop := NumberFieldCondition_51 fun {_ K} _ _ _ _ _ D => ∀ j, D.OrderCoeffCondition j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def IsDomainEvalCondition : Prop := NumberFieldCondition_51 fun {F _} _ _ _ _ _ D => ∀ j, D.OrderCoeffCondition j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), CoeffCondition_4 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, ValuationSubringAlgebraMapCondition j f.1 → ValuationSubringAlgebraMapCondition j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def ModelInProof : Prop := NumberFieldCondition_51 fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.OrderCoeffCondition j → ∃ (C : MvPolynomialPolynomialConstBallData D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.IsAdmissibleImpl ∧ (C.IsAlgClosedCondition fun _ : Unit => 1) ∧ CoeffCondition_4 μ Φ ∧
    (regularOff j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def ForAllDataFrameCondition_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  AlgebraMapRangeCondition F K g → (∃ t, (j t).order = 1) → OrderEncardCondition g (regularOff j) ∧
    (∃ C : MvPolynomialPolynomialConstBallData F g, C.IsAdmissibleImpl ∧ (C.IsAlgClosedCondition fun _ : Unit => 1) ∧ C.ring = regularOff j) ∧
    ∀ w : FinitePlace F, ValuationSubringAlgebraMapCondition_6 K g w.1 → ∃ (O : Subring F) (C : MvPolynomialPolynomialConstBallData O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.IsAdmissibleImpl ∧ (C.IsAlgClosedCondition fun _ : Unit => 1) ∧ CoeffCondition_4 μ Φ ∧
        (regularOff j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def SchemeSettingImpl : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  AlgebraMapRangeCondition F K g → (∃ t, (j t).order = 1) → IsPointedCurve g (regularOff j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → ValuationSubringAlgebraMapCondition_6 K g w.1 → GoodReduction g (regularOff j) w.1

def NumberFieldSubalgebraCondition_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  FormsLe m A h → InfinitePlaceFinitePlaceCondition_5 m A h

def SmallCondition_2 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → NumberFieldFinrankCondition_72 g r ε B →
  NumberFieldFinitePlaceCondition_25 g r ε (B + 2 * r * small g)

def SchemeSettingSmallConditionCondition : Prop := SchemeSettingImpl → SmallCondition_2

def ArithmeticCondition_527 : Prop := ValuationSubringIdealCondition_2 → NumberFieldPlaceCondition

def OrderConditionCondition_2 : Prop := ValuationSubringIdealCondition_2 → NumberFieldPlaceCondition → OrderCondition_3

def OrderConditionCondition : Prop := TopIntSmulSubData → ValuationSubringIdealCondition_2 → NumberFieldPlaceCondition → OrderCondition_3 → IsIntegrallyClosedCondition

def ArithmeticCondition_188 : Prop := TopIntSmulSubData → NumberFieldHeightOneSpectrum

def RegularCondition_5 : Prop := ValuationSubringIdealCondition_2 → RegularImpl → ModelSubmoduleCondition_2

def RegularCondition_2 : Prop := ValuationSubringIdealCondition_2 → RegularImpl → ModelSubmoduleCondition_2 → ValuationSubringFintyCondition

def RegularCondition_4 : Prop := ValuationSubringIdealCondition_2 → RegularImpl → ValuationSubringFintyCondition → IsIntegralAdjoinCondition

def RegularCondition_6 : Prop := TopIntSmulSubData → ValuationSubringIdealCondition_2 → NumberFieldPlaceCondition → RegularImpl → ValuationSubringFintyCondition → IsIntegralAdjoinCondition → IsDomainEvalCondition

def RegularModelCondition : Prop := TopIntSmulSubData → NumberFieldPlaceCondition → IsIntegrallyClosedCondition → NumberFieldHeightOneSpectrum → RegularImpl → ModelSubmoduleCondition_2 → IsDomainEvalCondition → ModelInProof

def ModelCondition_9 : Prop := TopIntSmulSubData → IsIntegrallyClosedCondition → NumberFieldHeightOneSpectrum → ModelInProof → ForAllDataFrameCondition_3

def ArithmeticCondition_517 : Prop := NumberFieldFinitePlaceCondition → NumberFieldSubalgebraCondition_20 → SchemeSettingSmallConditionCondition

structure BirationalData : Prop where
  closure : ValuationSubringIdealCondition_2
  regular : RegularImpl
  dimensionInProof_118 : NumberFieldSubalgebraCondition_20
  haveIPrime : ArithmeticCondition_527
  dimensionInProof_3 : OrderConditionCondition_2
  cardLeDistBound : OrderConditionCondition
  subgroupInProof_28 : ArithmeticCondition_188
  dimension : RegularCondition_5
  gEqInl : RegularCondition_2
  parameter : RegularCondition_4
  expansion : RegularCondition_6
  model : RegularModelCondition
  existsSubalgebraDistCondition : ModelCondition_9
  arithmeticCondition_89 : ArithmeticCondition_517

theorem BirationalData.top (s : BirationalData) (c : TopIntSmulSubData) (p : NumberFieldFinitePlaceCondition) :
    ForAllDataFrameCondition_3 ∧ SchemeSettingSmallConditionCondition := by
  have haveIPrime := s.haveIPrime s.closure
  have dimensionInProof_3 := s.dimensionInProof_3 s.closure haveIPrime
  have cardLeDistBound := s.cardLeDistBound c s.closure haveIPrime dimensionInProof_3
  have subgroupInProof_28 := s.subgroupInProof_28 c
  have dimension := s.dimension s.closure s.regular
  have gEqInl := s.gEqInl s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular gEqInl
  have expansion := s.expansion c s.closure haveIPrime s.regular gEqInl parameter
  have model := s.model c haveIPrime cardLeDistBound subgroupInProof_28 s.regular dimension expansion
  have existsSubalgebraDistCondition := s.existsSubalgebraDistCondition c cardLeDistBound subgroupInProof_28 model
  have arithmeticCondition_89 := s.arithmeticCondition_89 p s.dimensionInProof_118
  exact ⟨existsSubalgebraDistCondition, arithmeticCondition_89⟩

end Arithmetic.MilnorWood.Field
