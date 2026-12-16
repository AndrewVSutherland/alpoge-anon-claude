import P.CurvesOverFunctionFields.HeightDuality.AInter
import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module
open scoped NNReal

theorem addBoundArrGt : DualCondition_3 := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε discriminantDerivDeriv h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v hvImpl => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (cardLePow.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v hvImpl).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (oneLeMax _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, isAlgClosedIsLocalRing, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, ePImpl⟩ := hP M P H
  obtain ⟨N', -, q, matrixInProof_52⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', discriminantDerivDeriv.mono p, rfl⟩ _ ⟨N', discriminantDerivDeriv.mono q, rfl⟩ _ ⟨H, discriminantDerivDeriv, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ discriminantDerivDeriv, c _ (discriminantDerivDeriv.mono p), c _ (discriminantDerivDeriv.mono q), (hH F M η e).1 _ _ _ ePImpl, (hH F M η e).1 _ _ _ matrixInProof_52]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z discriminantDerivDeriv
  refine ⟨a * n, ?_⟩
  have := EffectiveFormImpl.add (EffectiveFormImpl.valuationLeSize hn a) ha
  rwa [ePImpl, matrixInProof_52, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end Arithmetic.ModuliHeights.HeightDuality
