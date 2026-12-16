import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.IteratedPreimage

namespace ProjectiveVarieties.K

theorem submonoidConditionMap : SmoothHypersurfacesProjectiveData → SubringMatrixCondition_2 := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy hAlgebraMapNeZero_2 h
  obtain ⟨m', π', p, q⟩ := SubmonoidCondition_6.rangeEqIdeal o.vEqZero hz hy.tb hAlgebraMapNeZero_2
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end ProjectiveVarieties.K
