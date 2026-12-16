import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.Lead
set_option autoImplicit false

namespace SmoothHypersurfaces

theorem boundOneLeAbs : MaxCandidateOrderCondition := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, b0Impl, b1Impl, hb⟩ := AbsNormPosOfNonZeroDivisorsExistsTheory.linearIndependentIdentity (AbsNormPosOfNonZeroDivisorsExistsTheory.castRingHomIdentity K) S g hg
  rw [h] at b1Impl
  exact ⟨γ, b, b0Impl, b1Impl.trans (AbsNormPosOfNonZeroDivisorsExistsTheory.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end SmoothHypersurfaces
