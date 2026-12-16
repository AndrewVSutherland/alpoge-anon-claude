import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



theorem powIdentity_789 {K : Type} [Field K] (s r u subIffAsIdeal zeroLocusGt η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (hcyImpl : subIffAsIdeal ≠ 0) (hcz : zeroLocusGt ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * subIffAsIdeal ^ k * r) ^ m)⁻¹ * ((subIffAsIdeal / zeroLocusGt) ^ m * (η / zeroLocusGt ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (zeroLocusGt ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem eventuallyNhdsIffOpens : ArithmeticSmoothCurveCondition_22 := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, hytImpl⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with hvImpl
  let O : X.Opens := ⟨t ∩ {z | IsUnitAt z v} ∩ ⋂ i, {z | u * s i ∈ localRing z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have hv0Impl : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [hvImpl] at hv0Impl
  have hr0 : r j ≠ 0 := by rintro h; simp [hvImpl, h] at hv0Impl
  have hcyImpl : c y ≠ 0 := by
    intro h; have := (ht y hytImpl).1; simp [h] at this
  refine ⟨O, j, ⟨⟨hytImpl, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [hvImpl, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, hzvImpl⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have hValueNonneg_21 : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [powIdentity_789 (s i) (r j) u (c y) (c z) η m k hu0 hr0 hcyImpl hcz hValueNonneg_21]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem hzvImpl.2.2 _

end Arithmetic.SmoothCurve.NodalFamilyLemmas
