module
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
public import P.Framework.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import P.Framework.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem ClosedSubmoduleSystem.continuousGtGrpOver (T : ClosedSubmoduleSystem) {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S) :
    ∃ hMap_5 : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMap_5 ∧ ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale (-β) (grpOver (y.step β))) (hMap_5 y).pt.1 :=
  ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.continuousGtGrpOver ⟨hm, grpOver, pure, hGrpOverIdentity_4⟩

structure GeometryPlace (𝔏 : Type) [CompleteRankLattice 𝔏] where
  T : ClosedSubmoduleSystem
  totalRank_eq_one : totalRank 𝔏 = 1
  realize : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (realize S)
  rank_realize : ∀ S, T.localRank (realize S) = val S
  B : Set T.toLatticeSystem.X
  closedConvex : IsClosedConvexNonempty B
  realizeFiltration : L2Filtration 𝔏 → T.toLatticeSystem.X
  realizeFiltration_mem : ∀ y, realizeFiltration y ∈ B
  continuous_realizeFiltration : Continuous realizeFiltration
  isLUB_realizeFiltration : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale (-β) (realize (y.step β))) (realizeFiltration y).pt.1

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)
def integralIdentity (n : v.T.toLatticeSystem.X) : ℝ := v.T.toLatticeSystem.logIndex n.pt.1
def isUnitIffEval (y : L2Filtration 𝔏) : v.T.toLatticeSystem.X := v.realizeFiltration y.shiftByNegFirstMoment
def b (y : L2Filtration 𝔏) (n : v.T.toLatticeSystem.X) : ℝ := limUnderAtTop (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) n
def placeInProof_4 (T : ClosedSubmoduleSystem) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S) : GeometryPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOverIdentity_4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Point.o, trivial⟩⟩
  realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose_spec.1
  isLUB_realizeFiltration := (T.continuousGtGrpOver hm grpOver pure hGrpOverIdentity_4).choose_spec.2

open ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData

private def pre : v.T.ClosedMatrixIdentityGrpOverCmpData 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩

private theorem preStep {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) : v.pre.RangeStepCondition_3 y.step (v.realizeFiltration y).pt.1 :=
  v.isLUB_realizeFiltration y hy

private theorem extOnDenseRangeEq {Y : Type} [MetricSpace Y] {f g : L2Filtration 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite → f y = g y) (y : L2Filtration 𝔏) : f y = g y :=
  congrFun (hf.ext_on L2Filtration.denseRangeInProof hg h) y

theorem subIdentity_2 : v.realize ⊤ = v.T.o := ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.subIdentity_2 v.pre
theorem subEqBot : v.realize ⊥ = ⊥ := ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.subEqBot v.pre

theorem lipschitzWithInProof_5 : LipschitzWith 1 v.realizeFiltration :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.realizeFiltration a) (v.realizeFiltration a') ≤ dist a a')
    L2Filtration.denseRangeInProof.denseRange_val
    (isClosed_le ((v.continuous_realizeFiltration.comp continuous_fst).dist (v.continuous_realizeFiltration.comp continuous_snd)) continuous_dist)
    fun a a' => (v.preStep a.2).filterLeDist (v.preStep a'.2) (L2Filtration.stepInProof_2 a.2) (L2Filtration.stepInProof_2 a'.2)

private theorem xMemSpan (a b : L2Filtration 𝔏) : dist (v.realizeFiltration a) (v.realizeFiltration b) ≤ dist a b := by
  simpa using v.lipschitzWithInProof_5.dist_le_mul a b

private theorem preStepRangeStepEq : v.realizeFiltration 0 = L2Point.o :=
  fEqG_11 ((IsLUB.unique (v.preStep L2Filtration.rangeStep_2) stepInProof_7).trans shiftNegNegEq.symm)

private theorem distIdentity_113 (y : L2Filtration 𝔏) : dist (v.realizeFiltration y) L2Point.o = radius y :=
  extOnDenseRangeEq (v.continuous_realizeFiltration.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.preStep hy).distIdentity_84 (L2Filtration.stepInProof_2 hy)) y

private theorem leAntisymmLipschitzWithGe (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.realizeFiltration (ξ • y)) (radius y) := fun s t => by
  refine le_antisymm ((v.xMemSpan _ _).trans_eq (RadialMetricAction.mulCommMatrixGe y s t)) ?_
  have h := abs_dist_sub_le (v.realizeFiltration (s • y)) (v.realizeFiltration (t • y)) L2Point.o
  rwa [v.distIdentity_113, v.distIdentity_113, RadialMetricAction.valuationIdentity_3, RadialMetricAction.valuationIdentity_3, ← sub_mul, abs_mul,
    abs_of_nonneg (RadialMetricAction.valueNonneg y), mul_comm] at h

private theorem placeEq (ξ : ℝ≥0) (y : L2Filtration 𝔏) : v.isUnitIffEval (ξ • y) = v.realizeFiltration (ξ • y.shiftByNegFirstMoment) :=
  congrArg v.realizeFiltration (L2Filtration.eqOrNeFieldSimpEq ξ y)

private theorem placeEqGe (y : L2Filtration 𝔏) : DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) := by
  simpa only [v.placeEq] using v.leAntisymmLipschitzWithGe y.shiftByNegFirstMoment

private theorem placeGe (y : L2Filtration 𝔏) : v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o := by
  rw [v.placeEq, RadialMetricAction.zero_smul', v.preStepRangeStepEq]

private theorem placeEqGe_2 (y : L2Filtration 𝔏) (n : v.T.toLatticeSystem.X) :
    v.b y n = limUnderAtTop (fun ξ : ℝ≥0 => v.realizeFiltration (ξ • y.shiftByNegFirstMoment)) n :=
  congrArg (limUnderAtTop · n) (funext fun ξ => v.placeEq ξ y)

theorem integralIdentityIdentity_8 (y : L2Filtration 𝔏) : v.integralIdentity (v.realizeFiltration y) = y.firstMoment :=
  extOnDenseRangeEq (f := fun y => v.integralIdentity (v.realizeFiltration y)) (L2Point.continuousIntegralIdentity.comp v.continuous_realizeFiltration) L2Filtration.continuousInProof_7
    (fun y hy => by rw [integralIdentity, (v.preStep hy).integralIdentity (L2Filtration.stepInProof_2 hy), (L2Filtration.stepInProof_2 hy).addEqRange]) y

theorem natAbsIdentity_10 (y : L2Filtration 𝔏) (c : ℝ) : (v.realizeFiltration (y.shift c)).pt.1 = v.T.scale (-c) (v.realizeFiltration y).pt.1 := by
  have e : v.realizeFiltration (y.shift c) = (v.realizeFiltration y).shift c := by
    refine extOnDenseRangeEq (f := fun y => v.realizeFiltration (y.shift c)) (g := fun y => (v.realizeFiltration y).shift c)
      (v.continuous_realizeFiltration.comp (L2Filtration.isometryGtNatAbs c).continuous)
      ((Isometry.of_dist_eq fun F G => L2Point.distIdentity_67 c F G).continuous.comp v.continuous_realizeFiltration) (fun y hy => ?_) y
    refine fEqG_11 (IsLUB.unique (v.preStep (L2Filtration.rangeNatAbs hy c)) ?_)
    rw [L2Point.shiftIdentity_2, shiftIdentity_7]
    exact (v.preStep hy).finrankEqSubmodule (L2Filtration.stepInProof_2 hy) c
  rw [e, L2Point.shiftIdentity_2, shiftIdentity_7]

theorem negNegPreStepEq (y : L2Filtration 𝔏) : (v.isUnitIffEval y).pt.1 = v.T.scale y.firstMoment (v.realizeFiltration y).pt.1 := by
  show (v.realizeFiltration (y.shift (-y.firstMoment))).pt.1 = _
  rw [natAbsIdentity_10, neg_neg]

theorem integralIdentityEq : v.isUnitIffEval 0 = L2Point.o := (congrArg v.realizeFiltration L2Filtration.valueEqZero_42).trans v.preStepRangeStepEq

theorem integralIdentityMem (y : L2Filtration 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _

theorem integralIdentityEqZero : v.integralIdentity L2Point.o = 0 := by rw [← v.preStepRangeStepEq, integralIdentityIdentity_8, L2Filtration.valueEqZero_6]

theorem grpOverIdentity_2 (y : L2Filtration 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.integralIdentity n = 0) :
    v.b y n = ∫ β, v.T.limUnderAtTop_2 (v.realize (y.step β)) n.pt.1 := by
  have hc : (Set.range y.shiftByNegFirstMoment.step).Finite := L2Filtration.rangeNatAbs hy _
  have h0Impl : v.T.toLatticeSystem.logIndex n.pt.1 = 0 := h0
  rw [v.placeEqGe_2, integralIdentity_14 (P := v.pre) hc (fun ξ => v.preStep (L2Filtration.rangeStep_3 hc ξ))
    (v.leAntisymmLipschitzWithGe y.shiftByNegFirstMoment) (by rw [RadialMetricAction.zero_smul', v.preStepRangeStepEq]) n]
  simp only [grpOverStep, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqStep, h0Impl, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.limUnderAtTop_2 (v.realize (y.step β)) n.pt.1) (-y.firstMoment)

theorem integralIdentityIdentity (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ∧ v.integralIdentity (v.isUnitIffEval y) = 0 ∧
    DistLimUnderCondition (fun ξ : ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.shiftByNegFirstMoment) ∧ v.isUnitIffEval ((0 : ℝ≥0) • y) = L2Point.o ∧
    ∀ n n', v.integralIdentity n = 0 → v.integralIdentity n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * dist n n' := by
  refine ⟨v.xMemSpan _ _, (v.integralIdentityIdentity_8 _).trans (L2Filtration.valueEqZero_13 v.totalRank_eq_one _), v.placeEqGe y, v.placeGe y,
    fun n n' _ _ => (v.placeEqGe y).subLeDist_24 (v.placeEqGe y') (fun t => ?_) n n'⟩
  rw [v.placeEq, v.placeEq, mul_comm, ← RadialMetricAction.dist_smul_eq_mul]
  exact v.xMemSpan _ _

theorem valueEqZero_16 (y : L2Filtration 𝔏) : v.b y L2Point.o = 0 := by
  rw [b, ← v.placeGe y]
  exact lamEqZero _

theorem natAbsEqMul (ξ : ℝ≥0) (c : ℝ) (y : L2Filtration 𝔏) (n) : v.b ((ξ • y).shift c) n = ξ * v.b y n := by
  rw [v.placeEqGe_2, v.placeEqGe_2, L2Filtration.natAbsIdentity_6 v.totalRank_eq_one, L2Filtration.eqOrNeFieldSimpEq,
    ← DistLimUnderCondition.mulIdentity_315 (v.leAntisymmLipschitzWithGe y.shiftByNegFirstMoment) ξ n]
  simp only [mul_smul]

theorem distSubZero (y : L2Filtration 𝔏) : IsGeodesicallyConcave (v.b y) := by
  unfold b
  exact distProj (v.placeEqGe y)

theorem distBound_13 (y : L2Filtration 𝔏) (n) : |v.b y n| ≤ radius y.shiftByNegFirstMoment * dist n L2Point.o := by
  simpa only [← b.eq_1, valueEqZero_16, sub_zero] using (v.placeEqGe y).subLeDist_11 n L2Point.o

theorem distIdentity_5 (y : L2Filtration 𝔏) : dist (v.isUnitIffEval y) L2Point.o = radius y.shiftByNegFirstMoment := v.distIdentity_113 y.shiftByNegFirstMoment

theorem integralIdentityIdentity_5 : IsClosedConvexNonempty {n ∈ v.B | v.integralIdentity n = 0} :=
  v.closedConvex.aevalIdentity_24 (L2Point.integralIdentityIdentity_5 ⟨L2Point.o, v.integralIdentityEqZero⟩)
    ⟨L2Point.o, v.integralIdentityEq ▸ v.integralIdentityMem 0, v.integralIdentityEqZero⟩

private theorem matrixLeLam_2 (u w : L2Filtration 𝔏) : conePairing u w ≤ limUnderAtTop (fun ξ : ℝ≥0 => v.realizeFiltration (ξ • u)) (v.realizeFiltration w) := by
  have mvPolynomialEqLam := v.leAntisymmLipschitzWithGe u
  have lim := (tendstoGeAtTop_2 (radius w ^ 2)).const_sub (conePairing u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (mvPolynomialEqLam.tendstoDist _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.xMemSpan w (t • u)) 2
  rw [RadialMetricAction.integrableOnEqIoi w, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity w u] at sq
  rw [distInProof_2, DistLimUnderCondition.distIdentity_46 mvPolynomialEqLam, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem matrixEqDist (y z : L2Filtration 𝔏) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ v.b y (v.isUnitIffEval z) ∧ ∀ n, v.integralIdentity n = 0 →
    dist n (v.isUnitIffEval y) ^ 2 ≤ dist n L2Point.o ^ 2 + radius y.shiftByNegFirstMoment ^ 2 - 2 * v.b y n :=
  ⟨v.placeEqGe_2 y _ ▸ v.matrixLeLam_2 _ _, fun n _ => by
    simpa only [one_smul, v.placeGe, ← b.eq_1] using (v.placeEqGe y).distBound_127 n⟩

theorem continuousPlaceEq (g : v.T.toLatticeSystem.X → v.T.toLatticeSystem.X) (hg : Isometry g) (γ : L2Filtration 𝔏 → L2Filtration 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.shiftByNegFirstMoment = (γ y).shiftByNegFirstMoment)
    (h : ∀ y, (Set.range y.step).Finite → v.realizeFiltration (γ y) = g (v.realizeFiltration y)) (y : L2Filtration 𝔏) (n) :
    v.isUnitIffEval (γ y) = g (v.isUnitIffEval y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.isUnitIffEval (γ w) = g (v.isUnitIffEval w) := fun w => (congrArg v.realizeFiltration (hc w)).symm.trans
    (extOnDenseRangeEq (v.continuous_realizeFiltration.comp hγ) (hg.continuous.comp v.continuous_realizeFiltration) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact distEqGt hg _ n
end GeometryPlace

end ArithmeticProofFramework
