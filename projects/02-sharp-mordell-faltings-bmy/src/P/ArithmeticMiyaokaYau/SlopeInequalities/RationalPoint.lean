import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem rationalPoint_6 : ArithmeticCondition_267 := by
  intro injectiveAlgebraMap_25 hSubmoduleLeM F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (hSubmoduleLeM K X).2.2 Y
  have hcR : C.RationalPointInProof F (Y.D X.x) := fun γ hγ => by rw [(injectiveAlgebraMap_25 F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w hw2Impl => ⟨(hw w).2.2 _ (G w) (h1 w hw2Impl).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w hw2Impl).2 j γ hγ, hcR γ hγ]⟩, fun v hvImpl => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v hvImpl
  refine ⟨fun w hw2Impl a U ha ha1Impl => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w hw2Impl a U ha ha1Impl
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, hValuePos_26, hIsIntegralIdentity_4, hPowLePowOfLeOne, expInProof_156⟩ := hB V hV
    have hL1Impl := (hw 1).2.1 _ θ hIsIntegralIdentity_4
    rw [pow_one] at hL1Impl
    refine ⟨θ * Y.D X.x, mul_ne_zero hValuePos_26 hc0, hL1Impl, fun w hw2Impl j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact hPowLePowOfLeOne w hw2Impl j
    · obtain ⟨h3, h4⟩ := expInProof_156 hT
      refine ⟨fun w hw2Impl j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w hw2Impl j

end Arithmetic.Parshin.PluricanonicalDegree
