import P.CurvesOverFunctionFields.LocalNodalReduction.ParMulLtOneOfLtOfLe

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem splitInProof : ArithmeticConditionCondition_4 := by
  intro G hAnalyticAtLeMax lamInProof_78 hVa L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.topInProof β) ∈ A := (M.isIntegralIff_3 hC β).mpr (M.topIdentity_4 β ▸ (hM.par _).1)
  have coeffEqSupport : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.algebraMapMembership_3 hC hV β
  obtain ⟨hitImpl, val⟩ := hVa L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.algebraMapLeOne_2 (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.topInProof β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.topInProof β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have zModMatrix := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hf.1 x h) (hg.1 x h)
    have comapIffValuation_3 := x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, hvImpl, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := coeffEqSupport _ (le x h v hvImpl)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := lamInProof_78 L Ω F t hB X b S M hM β _ (A.sub_mem hvImpl c1)
      obtain ⟨p, hp, q, hq, e2⟩ := rangeEqPar hC hM β n hc A hx hy coeffEqSupport
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have e3Impl := congrArg x.val e1
      rw [x.valuationBound_11 hC (hvImpl.1 x h) (c1.1 x h), comapIffValuation_3, sub_self, zModMatrix _ (A.add_mem (coeffEqSupport r hr) s1) _ hu.genMembership_2,
        va _ (coeffEqSupport r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), zModMatrix _ hx _ hp, zModMatrix _ hy _ hq, comapIffValuation_3,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at e3Impl
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v hvImpl)), _,
        A.add_mem h1 (A.mul_mem (coeffEqSupport d d1) (A.mul_mem hp hu.genMembership_2)), _,
        A.add_mem h2 (A.mul_mem (coeffEqSupport d d1) (A.mul_mem hq hu.genMembership_2)), d * r, u, hu.genMembership_2, ?_, ?_⟩
      · rw [map_mul, pow_succ, e3Impl.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.rangeBound
  · obtain ⟨x, h⟩ := hitImpl
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((hAnalyticAtLeMax L Ω F t hB X b S M hM β).1 x h).1.1
      ((hAnalyticAtLeMax L Ω F t hB X b S M hM _).1 x (M.overIff.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (coeffEqSupport (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (hAnalyticAtLeMax L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.rangeBoundIffTop.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
