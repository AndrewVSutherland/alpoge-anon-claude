import P.PointedCurveHeights.FamilyHeightBounds.WeilOfDiscs
import P.PointedCurveHeights.FamilyHeightBounds.DiscHeight
import P.FunctionFieldValuations.IntegralClosures.ReducePos
import P.FunctionFieldValuations.LaurentExpansions.SmoothCurve

namespace Arithmetic.SmoothCurve

theorem discsOfWeil : DiscsOfWeil := FunctionFieldValuations.smoothCurve FunctionFieldValuations.topTop_2

theorem discIsPsi : DiscIsPsi := sInfCondition_2 weilOfDiscs discsOfWeil

theorem isGLB_discHeight (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.genus + P.degree) :
    IsGLB {h | P.DiscLe h} (discHeight F P) := by
  obtain ⟨N, Φ, hΦ⟩ := complete _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := weilOfDiscs _ _ hyp (Φ i).toPointedFamily _ _ _ _ _ (Φ i).ample (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := discsOfWeil _ _ hyp (Φ i).toPointedFamily _ _ _ _ _ (Φ i).ample (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end Arithmetic.SmoothCurve
