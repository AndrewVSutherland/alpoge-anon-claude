import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.AckBound

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveFormImpl

theorem ackBoundFinrankPosMap : NumberFieldExpCondition → NumberFieldCardCondition_9 := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := hMap_42.ackBound hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := hMap_42.logLeFinrank K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, b0Impl, b1Impl, b2Impl⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, b0Impl, b1Impl.trans e, b2Impl⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end SmoothHypersurfaces.EffectiveFormImpl
