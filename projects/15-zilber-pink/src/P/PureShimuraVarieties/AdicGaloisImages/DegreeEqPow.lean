import P.PureShimuraVarieties.AdicGaloisImages.IsComplCast
import P.PureShimuraVarieties.AdicGaloisImages.DetKroneckerMulKroneckerMul

set_option autoImplicit false
namespace PureShimura.AdicGaloisImages.C

theorem idealInclusion (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) : SubringNumberFieldCondition := ptsIdentity fractionRingAlgebraMap l2Impl s3Impl cardGt

theorem degreeEqPow : SubmoduleCardCondition_2 := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, h6Impl⟩ := totalDegreeLeCard_3 ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (h6Impl i k).trans_eq (by simp)⟩

end PureShimura.AdicGaloisImages.C
