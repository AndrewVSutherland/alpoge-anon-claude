import P.PointedCurveHeights.FunctionFieldModels.SchemeSetting

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
open GenusImpl GenusImpl.NormalForms
open DiscFormComparison (OrderEncardCondition)

def SubringClosureCondition {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def SubgroupEquivBoxPminData : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (submoduleInProof_58 k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def SubalgebraIdealCondition_3 : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  OrderEncardCondition g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def CastPosDefCondition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), OrderEncardCondition g A → IsIntegrallyClosed A → SubringClosureCondition j A →
    AlgebraMapRangeCondition k K g ∧ (∃ t, (j t).order = 1) ∧ regularOff j = A

def NumberFieldSubalgebraCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → IsPointedCurve g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), AlgebraMapRangeCondition F K g ∧ (∃ t, (j t).order = 1) ∧
    regularOff j = A ∧ ∀ w : FinitePlace F, GoodReduction g A w.1 → ValuationSubringAlgebraMapCondition_6 K g w.1

def CardCarrierCondition : Prop := ValuationSubringIdealCondition_2 → SubgroupEquivBoxPminData

def ArithmeticCondition_522 : Prop := TopIntSmulSubData → SubalgebraIdealCondition_3

def ArithmeticConditionCondition_13 : Prop := TopIntSmulSubData → ValuationSubringIdealCondition_2 → NumberFieldPlaceCondition → SubgroupEquivBoxPminData → SubalgebraIdealCondition_3 → CastPosDefCondition

structure BirationalData : Prop where
  slope : CardCarrierCondition
  orderInProof_3 : ArithmeticCondition_522
  degreeLeGenus : ArithmeticConditionCondition_13

theorem BirationalData.top (s : BirationalData) (c : TopIntSmulSubData) (l : ValuationSubringIdealCondition_2) (p : NumberFieldPlaceCondition) :
    CastPosDefCondition := by
  have slope := s.slope l
  have orderInProof_3 := s.orderInProof_3 c
  have degreeLeGenus := s.degreeLeGenus c l p slope orderInProof_3
  exact degreeLeGenus

end Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
