import P.EffectiveAbelianVarieties.EtaleCoordinates.ToMulProductMap
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates

namespace AllData

open AlgebraicNumberSetting Filter Topology CategoryTheory AlgebraicGeometry Limits MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory Matrix TensorProduct hSubmoduleZModEqLeAddLeft
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem dimImp : EtaleCoordinatesCondition_13 := fun _ X => by
  obtain ⟨C⟩ := dimInProof_13 X
  exact ⟨⟨C.U, C.s, fun σ => (C.hasFDerivAtIdentity σ).imp fun _ h => h.1⟩⟩

theorem allData : OpensDimCondition := fun _ _ _ _ _ _ h => (hSubmoduleZModEqLeAddLeft.rangeEqIdeal h).1

end AllData
