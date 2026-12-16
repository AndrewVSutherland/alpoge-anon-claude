import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneModel

noncomputable section

open NumberField Filter
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

def NumberFieldSubalgebraCondition_16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve g A → (∀ (n : ℕ) (χ : Fin n → A →ₐ[F] F), Function.Injective χ →
    {w : FinitePlace F | ¬ MarkedReduction g χ w.1}.Finite) ∧
      ∀ I : Ideal A, I ≠ ⊥ → I.IsRadical → {w : FinitePlace F | ¬ DivisorReduction g I w.1}.Finite

namespace MarkedCurves.CharZeroIsHomogeneousCondition
open EqnLocallyOpensToBaseData

def NumberFieldSubalgebraCondition_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve g A → ∃ T : Finset A, Algebra.adjoin F (T : Set A) = ⊤ ∧ ∀ᶠ w : FinitePlace F in cofinite,
    ∃ (ι : A →ₐ[F] F⸨X⸩) (O : Subring F), CoeffSubmoduleCondition_4 g w.1 ι 1 (Algebra.adjoin O (T : Set A))

def NumberFieldAdjoinCondition_2 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R) (n : ℕ)
  (χ : Fin n → R →ₐ[F] F), Algebra.adjoin F (T : Set R) = ⊤ → Function.Injective χ →
    ∀ᶠ w : FinitePlace F in cofinite, ∀ O : Subring F, (∀ a, a ∈ O ↔ w a ≤ 1) →
      ArithmeticGeneratorsCondition_5 χ (Algebra.adjoin O (T : Set R)) w

def NumberFieldIdealCondition_17 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R)
  (I : Ideal R), I.IsRadical → Module.Finite F (R ⧸ I) → ∀ᶠ w : FinitePlace F in cofinite, ∀ (O : Subring F)
    (B : Subalgebra O R), (∀ a, a ∈ O ↔ w a ≤ 1) → B = Algebra.adjoin O (T : Set R) →
      Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def GenusCondition_13 : Prop := GenusImpl.NormalForms.TopIntSmulSubData → PlaneCurves.IsDomainIsIntegrallyClosedCondition_2 → NumberFieldSubalgebraCondition_31

theorem posEventuallyCofinite (existsSubalgebraDistCondition : NumberFieldSubalgebraCondition_31) (points : NumberFieldAdjoinCondition_2) (divisor : NumberFieldIdealCondition_17) (finrankEqA : SubalgebraIsIntegrallyClosed_3) :
    NumberFieldSubalgebraCondition_16 := by
  intro F _ _ g A pos hA
  obtain ⟨T, hT, h⟩ := existsSubalgebraDistCondition F g A pos hA
  refine ⟨fun n χ hχ => eventually_cofinite.1 ?_, fun I h₀ hI => eventually_cofinite.1 ?_⟩
  · filter_upwards [h, points F A T n χ hT hχ] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O b⟩
  · filter_upwards [h, divisor F A T I hI (finrankEqA F g A I hA h₀)] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O _ b rfl⟩

end MarkedCurves.CharZeroIsHomogeneousCondition
end Arithmetic.MilnorWood
