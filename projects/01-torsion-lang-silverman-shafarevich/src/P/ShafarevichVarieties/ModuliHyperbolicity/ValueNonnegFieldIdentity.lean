import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville
import P.ShafarevichVarieties.ModuliHyperbolicity.FieldIdentity

namespace SmoothHypersurfaces.Hodge

theorem valueNonnegFieldIdentity : NormedAddCommGroupInnerProduct_7 := fun _ _ _ _ x => ⟨M1Impl.linearIndependentIff_3 x, M1Impl.valueNonneg_3 x, M1Impl.iccHaveI x, M1Impl.gramEqDet x, M1Impl.evalEqZero x, M1Impl.fieldIdentity x⟩

end SmoothHypersurfaces.Hodge
