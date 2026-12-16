import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.ToMatrixApplySmulEqZero
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
namespace MixedShimura.SiegelModel.AdjoinRangeCondition
theorem existsMvPolynomialIdeal (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) : SubmoduleFilterCondition := fun g r 𝔲 s =>
  let ⟨n, D, ρ, h1, h2, h3, h4, h5, h6Impl⟩ := existsMvPolynomialIdeal_2 a.l.extInProof_7 a.l.extInProof_3 y.spanIdentity_13 g r 𝔲
  ⟨n, D, ρ, h1, h2, h3, h4, h5, s, h6Impl⟩
end MixedShimura.SiegelModel.AdjoinRangeCondition
