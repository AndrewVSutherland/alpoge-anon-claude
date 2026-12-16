module
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.RationalPointApproximation.StepIntegrals.BoundedDegree
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.GaussianModels.StepRankIntegrals.StepGt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

section PlaceImpl
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem integralIdentityEqZero_2 (y : L2Filtration 𝔏) : v.integralIdentity (v.isUnitIffEval y) = 0 :=
  (v.integralIdentityIdentity y y).2.1

theorem distBound_26 (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y y' :=
  (v.integralIdentityIdentity y y').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one y y')

theorem boundedDegree_62 {y : L2Filtration 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : StepCondition y.shiftByNegFirstMoment φ) :
    v.T.BoundedDegreeImpl (v.isUnitIffEval y).pt.1 φ :=
  ExistsNatOneDivLtTendstoOneDivAddTheory.boundedDegree_46 v hφ hy

theorem stepCondition_25 (hm : totalRank 𝔏 = 1) (y : L2Filtration 𝔏) (a : ℝ≥0) : StepCondition (y.truncate a).shiftByNegFirstMoment (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hupImpl : (y.truncate a).firstMoment ≤ a := by
    have hs : ∀ β, (y.truncate a).step β ≤ (L2Filtration.const (a : ℝ) : L2Filtration 𝔏).step β := by
      intro β
      rw [L2Filtration.stepIdentity, L2Filtration.constEqBot]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := L2Filtration.measureIdentityIntegralMonoAeLe hs
    rwa [L2Filtration.cardEqC, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.truncate a).firstMoment := by
    have hs : ∀ β, (L2Filtration.const (-(a : ℝ)) : L2Filtration 𝔏).step β ≤ (y.truncate a).step β := by
      intro β
      rw [L2Filtration.stepIdentity, L2Filtration.constEqBot]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := L2Filtration.measureIdentityIntegralMonoAeLe hs
    rwa [L2Filtration.cardEqC, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.truncate a).firstMoment ≤ -(a : ℝ) := by linarith
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqStep, L2Filtration.stepIdentity, if_pos h1]
  · have h1 : ¬ β - -(y.truncate a).firstMoment ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.truncate a).firstMoment ≤ (a : ℝ) := by push_neg; linarith
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqStep, L2Filtration.stepIdentity, if_neg h1, if_neg h2]

theorem distLePow_40 {x : L2Filtration 𝔏} (hx : IntegrableDoubleFactorialCondition x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.truncate a) ≤ 4 * radius x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.distIdentity_15 (σ := radius x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.truncate a) ^ 2 ≤ (4 * radius x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * radius x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.truncate a)]

theorem integralIdentityEqBoundedDegree_2 {x : L2Filtration 𝔏} (hx : IntegrableDoubleFactorialCondition x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toLatticeSystem.X, v.integralIdentity n = 0 ∧ v.T.BoundedDegreeImpl n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.isUnitIffEval x) ≤ 4 * radius x ^ 2 / a := by
  refine ⟨v.isUnitIffEval (x.truncate a), integralIdentityEqZero_2 v _, boundedDegree_62 v (by positivity) (stepCondition_25 v.totalRank_eq_one x a), ?_⟩
  calc dist (v.isUnitIffEval (x.truncate a)) (v.isUnitIffEval x) ≤ dist (x.truncate a) x := distBound_26 v _ _
    _ = dist x (x.truncate a) := dist_comm _ _
    _ ≤ 4 * radius x ^ 2 / a := distLePow_40 hx ha

end PlaceImpl

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem quantitativeInProof_26 {x : h.W.M.F} (hx : QuantitativeCondition h x) : IntegrableDoubleFactorialCondition x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact lawGaussianReal (W := h.W) hy

theorem integralIdentityEqBoundedDegree (p : valuationSubringInProof L) {x : h.W.M.F} (hx : QuantitativeCondition h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.surjectiveIffValuation p).T.toLatticeSystem.X, (h.surjectiveIffValuation p).integralIdentity n = 0 ∧ (h.surjectiveIffValuation p).T.BoundedDegreeImpl n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.surjectiveIffValuation p).isUnitIffEval x) ≤ 4 * radius x ^ 2 / a :=
  integralIdentityEqBoundedDegree_2 (h.surjectiveIffValuation p) (quantitativeInProof_26 h hx) ha

end Host

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory
