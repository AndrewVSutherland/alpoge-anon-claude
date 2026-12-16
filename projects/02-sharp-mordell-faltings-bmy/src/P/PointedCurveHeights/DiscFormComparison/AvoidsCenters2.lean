import P.PointedCurveHeights.DiscFormComparison.BaseChange
import P.PointedCurveHeights.CurvesDiscsAndForms.IsPolarForm

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
open GenusImpl (CoeffCondition_2 LowStepFtopData)
open GenusImpl.NormalForms (TopIntSmulSubData)
open DiscFormComparison (OrderEncardCondition SubalgebraAbsoluteValueCondition NumberFieldFinitePlaceCondition_26 SubalgebraIsIntegralCondition CoeffConditionBallCondition ArithmeticLocCondition primeAlgebraicNumbers)

def SubringCoeffConditionCondition : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), CoeffCondition_2 k u → LowStepFtopData S u →
  LowStepFtopData S u⁻¹

def AvoidsCenters : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), IsMarkedDisc g χ v ι μ →
  IsPolarForm m χ η → IsDisc g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), CoeffCondition_2 (2 * g) y ∧
    LowStepFtopData {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def NumberFieldSubalgebraCondition_23 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → OrderEncardCondition g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc g χ w.1 ι μ →
    IsPolarForm m χ η → IsIntegralForm m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def SubalgebraInfinitePlaceCondition : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → OrderEncardCondition g A →
  IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ → IsPolarForm m χ η → HasUnitMass m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def NumberFieldSubalgebraCondition_27 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), OrderEncardCondition g A → OrderEncardCondition g (extend A E) ∧
    ∃ χ' : Fin n → extend A E →ₐ[E] E, SamePoints χ χ' ∧
      ∀ h : ℝ, MarkedHeightLe g χ h → MarkedHeightLe g χ' (finrank F E * h)

def NumberFieldSubalgebraCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → OrderEncardCondition g A → MarkedHeightLe g χ h →
    PolarFormsLe m χ (m * (h + 4 * finrank ℚ F))

def ArithmeticGeneratorsCondition_9 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → MarkedHeightAt g n r ε B → NumberFieldFinrankCondition_149 g n r ε (B + 4 * r)

def ArithmeticGeneratorsCondition_4 : Prop := ∀ (g r : ℕ) (ε B : ℝ), NumberFieldFinrankCondition_149 g 0 r ε B → NumberFieldFinrankCondition_72 g r ε B

def AvoidsCentersCondition_5 : Prop := SubalgebraAbsoluteValueCondition → NumberFieldFinitePlaceCondition_26 → SubringCoeffConditionCondition → AvoidsCenters → NumberFieldSubalgebraCondition_23

def AvoidsCentersCondition_7 : Prop := SubalgebraAbsoluteValueCondition → SubalgebraIsIntegralCondition → CoeffConditionBallCondition → ArithmeticLocCondition → AvoidsCenters → SubalgebraInfinitePlaceCondition

def ArithmeticGeneratorsCondition_36 : Prop := TopIntSmulSubData → primeAlgebraicNumbers → NumberFieldSubalgebraCondition_27

def ArithmeticGeneratorsCondition_32 : Prop := primeAlgebraicNumbers → NumberFieldSubalgebraCondition_23 → SubalgebraInfinitePlaceCondition → NumberFieldSubalgebraCondition_18

def ArithmeticGeneratorsCondition_6 : Prop := NumberFieldSubalgebraCondition_27 → NumberFieldSubalgebraCondition_18 → ArithmeticGeneratorsCondition_9

structure BirationalData : Prop where
  convergentInProof_3 : SubringCoeffConditionCondition
  clear : AvoidsCenters
  convergentInProof_2 : AvoidsCentersCondition_5
  convergentInProof_5 : AvoidsCentersCondition_7
  convergentInProof : ArithmeticGeneratorsCondition_36
  convergentInProof_4 : ArithmeticGeneratorsCondition_32
  convergentInProof_6 : ArithmeticGeneratorsCondition_6
  convergentInProof_7 : ArithmeticGeneratorsCondition_4

theorem BirationalData.top (h : BirationalData) (cells : TopIntSmulSubData) (pull : SubalgebraAbsoluteValueCondition) (baseChangeInProof_3 : NumberFieldFinitePlaceCondition_26) (convergent : SubalgebraIsIntegralCondition)
    (baseChangeInProof : CoeffConditionBallCondition) (meanInProof : ArithmeticLocCondition) (maximalIdealEqLog : primeAlgebraicNumbers) : ArithmeticGeneratorsCondition_9 ∧ ArithmeticGeneratorsCondition_4 := by
  have convergentInProof_3 : SubringCoeffConditionCondition := h.convergentInProof_3
  have clear : AvoidsCenters := h.clear
  have convergentInProof_2 : NumberFieldSubalgebraCondition_23 := h.convergentInProof_2 pull baseChangeInProof_3 convergentInProof_3 clear
  have convergentInProof_5 : SubalgebraInfinitePlaceCondition := h.convergentInProof_5 pull convergent baseChangeInProof meanInProof clear
  have convergentInProof : NumberFieldSubalgebraCondition_27 := h.convergentInProof cells maximalIdealEqLog
  have convergentInProof_4 : NumberFieldSubalgebraCondition_18 := h.convergentInProof_4 maximalIdealEqLog convergentInProof_2 convergentInProof_5
  have convergentInProof_6 : ArithmeticGeneratorsCondition_9 := h.convergentInProof_6 convergentInProof convergentInProof_4
  have convergentInProof_7 : ArithmeticGeneratorsCondition_4 := h.convergentInProof_7
  exact ⟨convergentInProof_6, convergentInProof_7⟩

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
