import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.ScaleRootsAevalEqZeroPowLePowRight
set_option autoImplicit false

namespace UniformPoints.ScaleRootsAevalEqZeroScaleRootsNeTheory.W

theorem canonicalHeights_19 : UniformPoints.W.GroundNumberFieldCondition_4 := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := valuationLePow_12 d Δ m e
  refine ⟨f, S, N, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end UniformPoints.ScaleRootsAevalEqZeroScaleRootsNeTheory.W
