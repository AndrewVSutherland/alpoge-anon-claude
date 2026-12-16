import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.SmoothVarietyCounts.ScalarColumnImage
import P.ShafarevichVarieties.FlatIntegralModels.Transfer
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial
theorem localInProof_3 : BGtProperSummandNaturalData → ArithmeticCondition := fun o N c k J _ _ _ G x hI smImpl hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := onePoint_2.rangeEqIdeal hI (fun y y0Impl hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := smImpl k (RingHom.id k) y ⟨y0Impl, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.hMap_47 N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact CardBallCondition.mulMemI h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end ProjectiveVarieties.F
