import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem algebraMapSubEqIffEqAdd : PlaceConditionCondition_27 := by
  intro hZImpl hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.heightOneSpectrumEqAsIdeal
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => hZImpl k F (x - algebraMap k F c) (hnc c)
  haveI := hK.isAlgClosedInProof
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').oneLeFinrank 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').oneLeFinrank 1 (x - algebraMap k F c') := Or.inr (by omega)
    have continuousLinearMapInProof := (f c').subEqAddNeg hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at continuousLinearMapInProof
    exact (sub_eq_zero.mp ((f c').cEqZero_2 hC continuousLinearMapInProof)).symm
  exact Infinite.of_injective f hinj

end Arithmetic.FunctionFieldCurves
