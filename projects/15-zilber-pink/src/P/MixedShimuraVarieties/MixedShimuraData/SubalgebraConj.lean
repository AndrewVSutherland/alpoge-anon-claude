import P.MixedShimuraVarieties.MixedShimuraData.ExistsMvPolynomialIdeal
import P.MixedShimuraVarieties.MixedShimuraData.CastHomSumMulVec
import P.MixedShimuraVarieties.MixedShimuraData.ProductSubmodules
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant3
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant2
import P.MixedShimuraVarieties.MixedShimuraData.SubringCoefficientNormMap
import P.MixedShimuraVarieties.MixedShimuraData.ToCMemIff
import P.MixedShimuraVarieties.MixedShimuraData.SpanBound
import P.MixedShimuraVarieties.MixedShimuraData.CoeffEqConstantCoeff
import P.MixedShimuraVarieties.MixedShimuraData.IsSymmTrace
import P.MixedShimuraVarieties.MixedShimuraData.ToCLie
import P.MixedShimuraVarieties.MixedShimuraData.Subalgebra2
import P.MixedShimuraVarieties.MixedSiegelBounds.PairIdentitySubmoduleMatrix
import P.MixedShimuraVarieties.JacobiForms.PairIdentitySubmoduleMatrix

set_option autoImplicit false
namespace MixedShimura.SiegelModel

theorem ptsSubfieldIff (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : MatrixMatrixCondition_3 :=
  have pt := SiegelModel.pts a
  have b := toAffinePoint a.l.extInProof_7
  have t := subringCoefficientNormMap a b pt
  have f := vEqZero b a.l.extInProof_7 a.l.extInProof_9 pt IsSymmSubCondition.spanBoundPiNormLeIffOfNonneg
  subfieldIff a (AdjoinRangeCondition.existsMvPolynomialIdeal a y) b pt (NumberFieldFinrankCondition_4.isIntegralDistinct a pt t) f
    (coeffEqConstantCoeff ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9⟩ a.l.extInProof_3 a.G.f.conjInProof_15 a.b.hB1 a.b.extInProof_2 a.a.conjInProof_22 b t f)
    (Cc.coeffIdentity_3 a b pt t f IsSymmSubCondition.spanBound S.subgroupEquiv_2) (Eq.aevalNeEval a b pt) (SeparatingForms.centerInvariantCone x.cone S.ToIsHausdorffIsRegularTheory.uniformBounds_19 S.subgroupEquiv_2)
theorem subalgebraConj_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (d : MatrixMatrixCondition_3) : SubgroupConditionCondition_2 := subalgebraInProof_152
  (OptimalSubvarieties.JacobiForms.pairIdentitySubmoduleMatrix_2 a.G.f a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 a.l.extInProof_9 a.l.extInProof_3 a.l.extInProof_20 a.l.conjInProof_21 a.k.conjInProof_20 a.b.hB1 a.b.extInProof_13 a.b.extInProof_2 a.b.conjInProof_5
    a.b.conjInProof_8 a.b.conjInProof_4 a.b.conjInProof_13 a.a.conjInProof_22)
  (OptimalSubvarieties.JacobiForms.pairIdentitySubmoduleMatrix a.G.f a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 a.l.extInProof_9 a.l.extInProof_3 a.l.extInProof_20 a.l.extInProof_23 a.l.conjInProof_9 a.l.extInProof_28 a.k.conjInProof_20 a.b.hB1 a.b.extInProof_13
    a.b.extInProof_2 a.b.conjInProof_8 a.b.conjInProof_4 a.b.conjInProof_13 a.a.conjInProof_22) d
theorem subalgebraConj (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : SubgroupConditionCondition_2 := subalgebraConj_2 a (ptsSubfieldIff a x y)

end MixedShimura.SiegelModel
