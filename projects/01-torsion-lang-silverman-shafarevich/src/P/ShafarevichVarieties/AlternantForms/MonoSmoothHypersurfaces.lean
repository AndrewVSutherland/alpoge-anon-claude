import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.SmallHeightTwists.NatDegreeIdentity

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem monoSmoothHypersurfaces : NumberFieldCharZeroCondition_7 := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, s3Impl⟩ := SmoothHypersurfaces.hMaxEqBy_4.valuationIdentity_6 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := s3Impl F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end ProjectiveVarieties
