import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy
import P.MixedShimuraVarieties.MixedSiegelBounds.ExistsNontriviallyNormedFieldIs

set_option autoImplicit false
namespace MixedShimuraBounds.R2Impl
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData

theorem valuationRelativeInequalityAt (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) : BaseMatrixCondition := fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g)
    (OptimalSubvarieties.PrimesPminLogPminData.depGt (fderivGt g) (aevalEqZero_6 a d fderivGt al g))) fun M M0 ⟨⟨c, hMinpolyIdentityPar, valuationLtOne⟩, fderivGt, a0⟩ M3Impl r B κ _ θ 𝒯 b => by
  have submoduleInProof_8 := a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨⟨finiteSet, minpolyIdentity⟩, -⟩ := a.b.conjInProof_5 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨𝒟, -⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 a.l.extInProof_3 submoduleInProof_8 minpolyIdentity
  obtain ⟨hBaseInProof_4, finsuppAntidiagIffDegree⟩ := (fderivGt r ⊥ 𝒟 M3Impl B κ θ 𝒯 b).1
  refine ⟨⟨M0, M3Impl, ⟨c, hMinpolyIdentityPar, valuationLtOne⟩, 𝒯, b⟩, ⟨hBaseInProof_4, finsuppAntidiagIffDegree⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 M3Impl B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne z m')
    obtain ⟨n1, n2Impl⟩ := mul_ne_zero_iff.1 n
    obtain ⟨toNNRealSubmodule, powBoundInProof_3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := submoduleInProof_8.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 powBoundInProof_3) n2Impl, funext fun i =>
      (eq_div_of_mul_eq n2Impl (congrFun e (i, k.2))).trans (by simp only [intermediateFieldIdentity, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 toNNRealSubmodule) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [intermediateFieldIdentity, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((submoduleInProof_8.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end MixedShimuraBounds.R2Impl
