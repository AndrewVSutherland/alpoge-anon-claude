import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.Fin

theorem SmoothHypersurfaces.birationalCase : SmoothHypersurfaces.SzpiroImpl → SmoothHypersurfaces.NumberFieldHeightOneSpectrum_2 := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(SmoothHypersurfaces.SepSmulRightInjectiveTheory.fin (SmoothHypersurfaces.SepSmulRightInjectiveTheory.inlEqMvPolynomial _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨SmoothHypersurfaces.SepSmulRightInjectiveTheory.hom f a g.val, u⟩⟩
