import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.PiLpTrace
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem redRangeMap : MatrixIsSymmHermiteHermiteData → NumberFieldDimCondition := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (NormZsmulApplyToDualSymmApplyTheory.weierstrassPIdentity K g).1
  obtain ⟨b, hb⟩ := hc _ (NormZsmulApplyToDualSymmApplyTheory.M K g) _ ((NormZsmulApplyToDualSymmApplyTheory.Q K g).comp (NormZsmulApplyToDualSymmApplyTheory.M K g).subtype.toAddMonoidHom) rfl (NormZsmulApplyToDualSymmApplyTheory.weierstrassPIdentity K g).2.2
  exact NormZsmulApplyToDualSymmApplyTheory.fin K g c l b hb
end SmoothHypersurfaces
