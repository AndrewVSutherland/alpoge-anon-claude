import P.PureShimuraVarieties.HermitianSymmetricDomains.PolynomialIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.MulBoundCardGt
import P.PureShimuraVarieties.HermitianSymmetricDomains.MulVecSumNil
set_option autoImplicit false
namespace PureShimura.R
theorem aevalIffImp : LieSubmonoidCondition := fun _ _ _ h _ h' => (L.aevalIff_3 h h').imp fun _ a => a.2
theorem polynomialIdentityEqIdeal (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) : SubmoduleIsHomogeneousCondition := polynomialIdentity fractionRingAlgebraMap l2Impl s3Impl cardGt aevalIffImp
end PureShimura.R
