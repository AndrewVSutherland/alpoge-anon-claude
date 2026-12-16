import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

private theorem natDegreeNeEval {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : BothOffVData L t) (b : FieldPointAbsoluteValueStrictData L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.algebraMapEqOne (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.algebraMapLeOne_2 l)).trans_lt h

theorem algebraMapInProof_53 : GroundAvoidsCentersCondition_7 := by
  intro G _ hF hV hC L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.aevalEqAlgebraMap
  have := hB.infiniteInProof
  obtain ⟨P, hP, h⟩ := hC L Ω F t hB X b S M hM β c hc hmid
  have comapIffValuation_3 : ∀ l e, (P l).val (algebraMap Ω F e) = e := fun l e =>
    (P l).algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 e
  have ex : ∀ a, ∃ s, ∀ᶠ l in Filter.cofinite, (P l).oneLeFinrank 0 a ∧ b.1 ((P l).val a) = s := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, .of_forall fun l => ⟨Or.inl ha, by rw [ha, ← map_zero (algebraMap Ω F), comapIffValuation_3, map_zero]⟩⟩
    · obtain ⟨s, -, hs⟩ := h a ha
      exact ⟨s, hs.mono fun l h => ⟨Or.inr h.1.ge, h.2⟩⟩
  choose μ hμ using ex
  have const : ∀ e, μ (algebraMap Ω F e) = b.1 e := fun e => by
    obtain ⟨l, -, h⟩ := (hμ (algebraMap Ω F e)).exists
    rw [← h, comapIffValuation_3]
  let m : Valuation F ℝ≥0 :=
    { toFun := μ
      map_zero' := by simpa using const 0
      map_one' := by simpa using const 1
      map_mul' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a * a')))).exists
        rw [← h1.2, ← h2.2, ← h3.2, (P l).algebraMapInProof_2 cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h1.1 h2.1, map_mul]
      map_add_le_max' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a + a')))).exists
        change μ (a + a') ≤ max (μ a) (μ a')
        rw [← h1.2, ← h2.2, ← h3.2, (P l).addNePadicValRat cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 h1.1 h2.1]
        exact Valuation.map_add _ _ _ }
  have hm : M.ParAlgebraMapCondition b.1 β c m := by
    refine ⟨fun e => ⟨const e, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨l, h1, h2, hl⟩ := ((hμ (M.par β / algebraMap Ω F c - algebraMap Ω F e)).and
        ((natDegreeNeEval (G.spanRange_3.mean L Ω t hB) b one_ne_zero e).and (Filter.eventually_cofinite_ne 0))).exists
      have h3 := (hM.par β).1.1 _ (hP l hl).1
      have h4 : algebraMap Ω F c ≠ 0 := by simpa using hc
      have h5 := cl.ratFunc Ω F (P l) c hc
      have h6Impl : (P l).oneLeFinrank 0 (M.par β / algebraMap Ω F c) := by
        simpa [div_eq_mul_inv] using (P l).algebraMapInProof_3 cl.unfoldVAdd h3 ((P l).inrOrderIdentity cl h4 h5)
      change μ _ = _
      rw [← h1.2, (P l).valuationBound_11 cl h6Impl ((P l).algebraMapInProof_4 cl.ratFunc e), (P l).mvPolynomialIdentity_17 cl h3 h4 h5, (hP l hl).2, comapIffValuation_3, comapIffValuation_3,
        mul_div_cancel_right₀ _ hc]
      simpa using h2
    · obtain ⟨l, h1, hl⟩ := ((hμ a).and (Filter.eventually_cofinite_ne 0)).exists
      have h2 := ((hV L Ω F t hB X b S M hM β).2 a ha).2 _ (hP l hl).1
      change μ a ≤ 1
      rw [← h1.2, ← sub_add_cancel ((P l).val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
      exact Valuation.map_add_le _ h2.le (b.algebraMapLeOne_2 _)
  refine ⟨m, hm, fun c' m' hc' hm' => Valuation.ext fun a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  have hc0 : c' ≠ 0 := fun h => hc (by simpa [h] using hc'.symm)
  have line : ∀ ξ, m' (M.par β - algebraMap Ω F ξ) = m (M.par β - algebraMap Ω F ξ) := fun ξ => by
    rw [hm.1.algebraMapEqMax hc, hm'.1.algebraMapEqMax hc0, hc']
  have par : m' (M.par β) = m (M.par β) := by simpa using line 0
  obtain ⟨e, k, n, u, -, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  simp only [hm.1.mulIdentity_192, hm'.1.mulIdentity_192, map_mul, Finsupp.prod, map_prod, map_zpow₀, line, par,
    hu.oneIdentity_45 cl m hm.2, hu.oneIdentity_45 cl m' hm'.2]

end Arithmetic.FunctionFieldCurves.LocalImpl
