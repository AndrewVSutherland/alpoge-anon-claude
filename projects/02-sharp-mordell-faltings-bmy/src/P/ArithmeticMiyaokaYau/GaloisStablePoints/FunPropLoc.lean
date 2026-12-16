import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.GenusDimCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.DataImpl Parshin.DataImpl.SubringOrderExponentTestData
open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem funPropLoc : LocDataCondition_3 := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.ExplicitConstantsFormImpl.dimInProof_16 T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h3Impl, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.dimBound_7 κ.matrixPos_2
    κ.valueNonneg_90 κ.oneBound_32 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h3Impl, h4.trans ?_⟩
  rw [IntMetricSpaceMulActionDepClass.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end Arithmetic.EffectiveFormImpl
