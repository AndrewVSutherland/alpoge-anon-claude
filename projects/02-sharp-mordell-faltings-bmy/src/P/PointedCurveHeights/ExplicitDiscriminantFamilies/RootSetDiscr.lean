import P.PointedCurveHeights.CurvesDiscsAndForms.OddNatDegreeCondition
import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic.MilnorWood.CosSinDistCondition
open CoversAndRothBounds

def finsuppMembership {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def NumberFieldFinsuppMembership : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (finsuppMembership n u).Monic ∧
  (finsuppMembership n u).natDegree = n + 1 ∧ (finsuppMembership n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ finsuppMembership n (algebraMap F E u) = ∏ i, (X - C (α i)))

def NumberFieldFinitePlaceCondition_52 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → finsuppMembership n u = ∏ i, (X - C (α i)) → w K ≤ matrixIdentity_59 w.1 α

def NumberFieldIsIntegralCondition_5 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → finsuppMembership n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ diffHeight α

def NumberFieldIsIntegralCondition_2 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ MvPolynomialSubtypeCondition (finsuppMembership n u) w}.Finite ∧ primeSum {w | ¬ MvPolynomialSubtypeCondition (finsuppMembership n u) w} ≤ finrank ℚ F * Real.log m

def NumberFieldFinrankCondition_232 : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def zMemSubmodule (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def IoiCondition : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  zMemSubmodule e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def ArithmeticCondition_440 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  zMemSubmodule e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def SizeCastRingHomCondition : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * zMemSubmodule e t

def MonicNatDegreeCondition_12 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def ArithmeticCondition_564 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinsuppMembership

def ArithmeticCondition_378 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinsuppMembership → NumberFieldFinitePlaceCondition_52

def ArithmeticCondition_348 : Prop := NumberFieldFinitePlaceCondition_52 → NumberFieldIsIntegralCondition_5

def ArithmeticCondition_500 : Prop := NumberFieldFinitePlaceCondition → NumberFieldFinsuppMembership → NumberFieldIsIntegralCondition_2

def HeightBelowElimConditionCondition : Prop := NumberFieldFinsuppMembership → NumberFieldIsIntegralCondition_5 → NumberFieldIsIntegralCondition_2 → NumberFieldInjectiveCondition

def ArithmeticCondition_409 : Prop := NumberFieldFinsuppMembership → NumberFieldIsIntegralCondition_5 → NumberFieldIsIntegralCondition_2 → NumberFieldFinrankCondition_232 → NumberFieldFinrankCondition_89

def IoiConditionCondition : Prop := CharZeroFaithfulSMulCondition → IoiCondition → ArithmeticCondition_440 → SizeCastRingHomCondition → MonicNatDegreeCondition_12

def ArithmeticCondition_485 : Prop := MonicNatDegreeCondition_12 → OddMonicCondition

def ArithmeticCondition_511 : Prop := CharZeroFaithfulSMulCondition → MonicNatDegreeCondition_12 → OddNatDegreeCondition

structure BirationalData : Prop where
  rootSetInProof_4 : NumberFieldFinrankCondition_232
  ioiCondition_2 : IoiCondition
  arithmeticCondition_141 : ArithmeticCondition_440
  rootSetInProof_3 : SizeCastRingHomCondition
  arithmeticCondition_87 : ArithmeticCondition_564
  arithmeticCondition_144 : ArithmeticCondition_378
  arithmeticCondition_80 : ArithmeticCondition_348
  arithmeticCondition_137 : ArithmeticCondition_500
  rootSetInProof_2 : HeightBelowElimConditionCondition
  arithmeticCondition_98 : ArithmeticCondition_409
  rootSetInProof_5 : IoiConditionCondition
  arithmeticCondition_60 : ArithmeticCondition_485
  arithmeticCondition_113 : ArithmeticCondition_511

theorem BirationalData.top (s : BirationalData) (h₁ : CharZeroFaithfulSMulCondition) (h₂ : NumberFieldFinitePlaceCondition) :
    NumberFieldInjectiveCondition ∧ NumberFieldFinrankCondition_89 ∧ OddMonicCondition ∧ OddNatDegreeCondition := by
  have arithmeticCondition_87 := s.arithmeticCondition_87 h₁
  have arithmeticCondition_144 := s.arithmeticCondition_144 h₁ arithmeticCondition_87
  have arithmeticCondition_80 := s.arithmeticCondition_80 arithmeticCondition_144
  have arithmeticCondition_137 := s.arithmeticCondition_137 h₂ arithmeticCondition_87
  have rootSetInProof_2 := s.rootSetInProof_2 arithmeticCondition_87 arithmeticCondition_80 arithmeticCondition_137
  have arithmeticCondition_98 := s.arithmeticCondition_98 arithmeticCondition_87 arithmeticCondition_80 arithmeticCondition_137 s.rootSetInProof_4
  have rootSetInProof_5 := s.rootSetInProof_5 h₁ s.ioiCondition_2 s.arithmeticCondition_141 s.rootSetInProof_3
  have arithmeticCondition_60 := s.arithmeticCondition_60 rootSetInProof_5
  have arithmeticCondition_113 := s.arithmeticCondition_113 h₁ rootSetInProof_5
  exact ⟨rootSetInProof_2, arithmeticCondition_98, arithmeticCondition_60, arithmeticCondition_113⟩

end Arithmetic.MilnorWood.CosSinDistCondition
