import P.PointedCurveHeights.FamilyHeightBounds.SmoothCurveFiniteBad
import P.PointedCurveHeights.FamilyHeightBounds.WeilOfDiscs
import P.PointedCurveHeights.FamilyHeightBounds.AddBound
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightAckermannBounds

namespace Arithmetic.SmoothCurve

theorem discMordell_ack : DiscMordell fun s => ack 19 (s + 5) :=
  degSum (G' := fun s => ack 19 (s + 5)) finiteBad topFilter_3.topFilter (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((heightAckermannBounds s).1 n le F E P u f α S deg a b c).trans
      (sqrtLeExp S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((heightAckermannBounds s).2 g pos).2 n le).1

theorem sharpMordellWith_ack : SharpMordellWith fun s => ack 19 (s + 5) := reducePres weilOfDiscs discMordell_ack

end Arithmetic.SmoothCurve
