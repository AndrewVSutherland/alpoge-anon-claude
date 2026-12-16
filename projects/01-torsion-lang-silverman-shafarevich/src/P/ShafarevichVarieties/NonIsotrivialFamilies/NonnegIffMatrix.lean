import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.NonIsotrivialFamilies.Bound

open scoped ComplexOrder

namespace SmoothHypersurfaces

theorem nonnegIffMatrix : NormedAddCommGroupInnerProduct_6 := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (TendstoFilterCondition.gramEqDet x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (TendstoFilterCondition.bound x h)⟩

end SmoothHypersurfaces
