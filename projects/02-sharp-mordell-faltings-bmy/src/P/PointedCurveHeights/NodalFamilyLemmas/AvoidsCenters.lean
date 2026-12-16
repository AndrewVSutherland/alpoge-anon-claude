import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace avoidsCenters

theorem rangeIffPresheaf {ι K : Type} [Field K] (w : ι → K) {x : K}
    (hx : x ∈ Subring.closure (Set.range w)) :
    x ∈ Set.range (MvPolynomial.eval₂Hom (Int.castRingHom K) w) := by
  have hle : Subring.closure (Set.range w) ≤
      (MvPolynomial.eval₂Hom (Int.castRingHom K) w).range := by
    rw [Subring.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp⟩
  exact hle hx

theorem valuationEqSubring {ι K : Type} [Field K] (w : ι → K) {x : K}
    (hx : x ∈ Subfield.closure (Set.range w)) :
    ∃ d ∈ Subring.closure (Set.range w), d ≠ 0 ∧ d * x ∈ Subring.closure (Set.range w) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  by_cases h : z = 0
  · exact ⟨1, Subring.one_mem _, one_ne_zero, by simp [h]⟩
  · refine ⟨z, hz, h, ?_⟩
    have e : z * (y / z) = y := by field_simp
    rw [e]
    exact hy

end avoidsCenters

theorem avoidsCenters : AvoidsCentersCondition := by
  intro _ ι K _ w α hα
  obtain ⟨p, hp0, hpα⟩ := hα
  set S := Subring.closure (Set.range w) with hSdef
  let q : Polynomial K := p.map (algebraMap (Subfield.closure (Set.range w)) K)
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap (Subfield.closure (Set.range w)) K).injective).2 hp0
  have hQBound_4 : q.eval α = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpα
  have hcoefImpl : ∀ n, q.coeff n ∈ Subfield.closure (Set.range w) := fun n => by
    simp only [q, Polynomial.coeff_map]
    exact (p.coeff n).2
  choose d hdSImpl hd0Impl hdx using fun n => avoidsCenters.valuationEqSubring w (hcoefImpl n)
  let D : K := ∏ n ∈ q.support, d n
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => hd0Impl n
  let r : Polynomial K := Polynomial.C D * q
  have hr : ∀ n, r.coeff n ∈ S := by
    intro n
    simp only [r, D, Polynomial.coeff_C_mul]
    by_cases hn : n ∈ q.support
    · rw [← Finset.prod_erase_mul _ _ hn, mul_assoc]
      exact S.mul_mem (S.prod_mem fun m _ => hdSImpl m) (hdx n)
    · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]
      exact S.zero_mem
  have hlift : r ∈ Polynomial.lifts (MvPolynomial.eval₂Hom (Int.castRingHom K) w) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact avoidsCenters.rangeIffPresheaf w (hr n)
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts r).1 hlift
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hD0) hq0Impl
  · rw [hP]
    simp [Polynomial.IsRoot, r, hQBound_4]

end Arithmetic.SmoothCurve.NodalFamilyLemmas
