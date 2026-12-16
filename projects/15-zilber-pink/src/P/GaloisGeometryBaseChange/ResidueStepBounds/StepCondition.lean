module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.RationalPointApproximation.StepIntegrals.MatrixBound2
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
import P.RationalPointApproximation.StepIntegrals.DistIdentity
import P.RationalPointApproximation.StepIntegrals.StepCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.TendstoOrderLeOfForallPosLeAddTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace TendstoOrderLeOfForallPosLeAddTheory_2

def StepCondition_11 {K : Type} [Field K] (W : GaussianGeometry K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.stepSubspaces

theorem stepCondition_17 {K : Type} [Field K] {W : GaussianGeometry K} {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : StepCondition_11 W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem StepCondition_11.inlBound {K : Type} [Field K] {W : GaussianGeometry K} {y : W.M.F} (h : StepCondition_11 W y) (δ θ : ℝ)
    (hδ : 0 < δ) : StepCondition_11 W (y.discretize δ θ hδ) :=
  fun a => h _

theorem StepCondition_11.inlConditionLeDist {K : Type} [Field K] {W : GaussianGeometry K} {y : W.M.F} (h : StepCondition_11 W y) (R : ℝ≥0) :
    StepCondition_11 W (y.truncate R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.stepSubspaces
  split_ifs
  · exact W.subMembership_2
  · exact h a
  · exact W.subMembership_3

theorem rangeStrictBound {K : Type} [Field K] {W : GaussianGeometry K} (hm : totalRank (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : StepCondition_11 W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ StepCondition_11 W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (L2Filtration.tendstoGtDist_2 (y.discretize (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.discretize (ε / 2) 0 hδ).truncate n, L2Filtration.rangeInlBound y 0 hδ n, (h.inlBound _ _ _).inlConditionLeDist _, ?_⟩
  have h1 : dist y (y.discretize (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using L2Filtration.distLeMul (θ := 0) hδ y
  calc dist y ((y.discretize (ε / 2) 0 hδ).truncate n)
      ≤ dist y (y.discretize (ε / 2) 0 hδ) + dist (y.discretize (ε / 2) 0 hδ) ((y.discretize (ε / 2) 0 hδ).truncate n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end TendstoOrderLeOfForallPosLeAddTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {y z : h.W.M.F}

theorem rangeStepEq_3 (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.surjectiveIffValuation p).realizeFiltration (h.W.actFiltration g y) = (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.surjectiveIffValuation p).realizeFiltration y) := by
  have algebraMapInProof_147 : (Set.range (h.W.actFiltration g y).step).Finite := by
    have e : Set.range (h.W.actFiltration g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.stepEqAct]
    rw [e]; exact hy.image _
  have hu := (h.surjectiveIffValuation p).isLUB_realizeFiltration y hy
  have hw := (h.surjectiveIffValuation p).isLUB_realizeFiltration _ algebraMapInProof_147
  have hGrpOverIdentity_9 : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.detEqFromCols p).T.scale β ((h.detEqFromCols p).grpOver S) ∈ (h.detEqFromCols p).T.C Unit :=
    fun S β => (h.detEqFromCols p).T.scale_mem_C β _ ((h.detEqFromCols p).hGrpOverIdentity S).1.1
  have key : ∀ β : ℝ, (h.detEqFromCols p).T.scale (-β) ((h.detEqFromCols p).grpOver ((h.W.actFiltration g y).step β)) =
      (h.aevalEqValuationSubring p).app g ((h.detEqFromCols p).T.scale (-β) ((h.detEqFromCols p).grpOver (y.step β))) := by
    intro β
    rw [h.W.stepEqAct, ← h.actIdentity_2 p g]
    exact ((h.aevalEqValuationSubring p).scale g (-β) _ ((h.detEqFromCols p).hGrpOverIdentity _).1.1).symm
  set u := ((h.surjectiveIffValuation p).realizeFiltration y).pt.1 with starProjectionInProof
  set w := ((h.surjectiveIffValuation p).realizeFiltration (h.W.actFiltration g y)).pt.1 with algebraMapInProof_188
  have submoduleInProof_74 : u ∈ (h.detEqFromCols p).T.C Unit := (h.detEqFromCols p).T.L_le_C Unit ((h.surjectiveIffValuation p).realizeFiltration y).pt.2
  have inrSubmodule : w ∈ (h.detEqFromCols p).T.C Unit := (h.detEqFromCols p).T.L_le_C Unit ((h.surjectiveIffValuation p).realizeFiltration (h.W.actFiltration g y)).pt.2
  have hle1 : w ≤ (h.aevalEqValuationSubring p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.detEqFromCols p).T.scale (-β) ((h.detEqFromCols p).grpOver ((h.W.actFiltration g y).step β)) ≤ _
    rw [key, (h.aevalEqValuationSubring p).valuationIffComap g (hGrpOverIdentity_9 _ _) submoduleInProof_74]
    exact hu.1 ⟨β, rfl⟩
  have hAppEqMem : (h.aevalEqValuationSubring p).app g⁻¹ w ∈ (h.detEqFromCols p).T.C Unit := (h.aevalEqValuationSubring p).mem g⁻¹ _ inrSubmodule
  have hle2 : (h.aevalEqValuationSubring p).app g u ≤ w := by
    have e := (h.aevalEqValuationSubring p).appEqS_2 g inrSubmodule
    have : u ≤ (h.aevalEqValuationSubring p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.detEqFromCols p).T.scale (-β) ((h.detEqFromCols p).grpOver (y.step β)) ≤ _
      rw [← (h.aevalEqValuationSubring p).valuationIffComap g (hGrpOverIdentity_9 _ _) hAppEqMem, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.aevalEqValuationSubring p).valuationIffComap g submoduleInProof_74 hAppEqMem).2 this
  have heq : w = (h.aevalEqValuationSubring p).app g u := le_antisymm hle1 hle2
  exact L2Point.ext (Subtype.ext heq)

theorem isometryContinuousEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) :
    (h.surjectiveIffValuation p).isUnitIffEval (h.W.actFiltration g y) = (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.surjectiveIffValuation p).isUnitIffEval y) ∧
      (h.surjectiveIffValuation p).b (h.W.actFiltration g y) ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) = (h.surjectiveIffValuation p).b y n := by
  refine (h.surjectiveIffValuation p).continuousPlaceEq ((h.aevalEqValuationSubring p).shiftBoundSubtype g) ((h.aevalEqValuationSubring p).isometryInProof_3 g) (h.W.actFiltration g)
    (h.W.isometryInProof_2 g).continuous (fun ξ y => h.W.subgroupEquivNatAbsEq g ξ y) (fun y => ?_)
    (fun y hy => rangeStepEq_3 h p g y hy) y n
  show h.W.actFiltration g (y.shift (-y.firstMoment)) = (h.W.actFiltration g y).shift (-(h.W.actFiltration g y).firstMoment)
  rw [h.W.natAbsIdentity_3, h.W.subgroupEquivMatrixEq]

theorem artinLSeriesEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) :
    (h.surjectiveIffValuation p).isUnitIffEval (h.W.actFiltration g y) = (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.surjectiveIffValuation p).isUnitIffEval y) :=
  (isometryContinuousEq h p g y L2Point.o).1

theorem sumCongrEq (g : renamingGroup MixedAlphabetIndex) (z : h.W.M.F) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) :
    (h.surjectiveIffValuation p).b (h.W.actFiltration g z) ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) = (h.surjectiveIffValuation p).b z n :=
  (isometryContinuousEq h p g z n).2

theorem distIdentity_22 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    dist ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x)) ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x')) = dist (h.W.F x).shiftByNegFirstMoment (h.W.F x').shiftByNegFirstMoment := by
  set v := h.surjectiveIffValuation p with hvImpl
  have hex : ∀ {a b : h.W.M.F}, TendstoOrderLeOfForallPosLeAddTheory_2.StepCondition_11 h.W a → TendstoOrderLeOfForallPosLeAddTheory_2.StepCondition_11 h.W b → ∀ c c',
      v.realize (a.step c ⊔ b.step c') = v.realize (a.step c) ⊔ v.realize (b.step c') := by
    intro a b ha hb c c'
    exact h.hGrpOverIdentity_6 p _ (ha c) _ (hb c')
  have ha : TendstoOrderLeOfForallPosLeAddTheory_2.StepCondition_11 h.W (h.W.F x).shiftByNegFirstMoment := fun c => TendstoOrderLeOfForallPosLeAddTheory_2.stepCondition_17 hx _
  have hb : TendstoOrderLeOfForallPosLeAddTheory_2.StepCondition_11 h.W (h.W.F x').shiftByNegFirstMoment := fun c => TendstoOrderLeOfForallPosLeAddTheory_2.stepCondition_17 hx' _
  show dist (v.realizeFiltration (h.W.F x).shiftByNegFirstMoment) (v.realizeFiltration (h.W.F x').shiftByNegFirstMoment) = _
  have evalBoundInProof : ∀ y z : h.W.M.F, dist (v.realizeFiltration y) (v.realizeFiltration z) ≤ dist y z := fun y z => by
    simpa using v.lipschitzWithInProof_5.dist_le_mul y z
  refine le_antisymm (evalBoundInProof _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, uniformPointsSucc⟩ := TendstoOrderLeOfForallPosLeAddTheory_2.rangeStrictBound v.totalRank_eq_one ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, dbImpl⟩ := TendstoOrderLeOfForallPosLeAddTheory_2.rangeStrictBound v.totalRank_eq_one hb (ε := ε / 4) (by positivity)
  have e := ValuationSubringOverCondition_2.distIdentity_87 v fa fb (hex pa pb)
  have l1 := evalBoundInProof (h.W.F x).shiftByNegFirstMoment a'
  have l2Impl := evalBoundInProof (h.W.F x').shiftByNegFirstMoment b'
  have t1 := dist_triangle4 (h.W.F x).shiftByNegFirstMoment a' b' (h.W.F x').shiftByNegFirstMoment
  have t2 := dist_triangle4 (v.realizeFiltration a') (v.realizeFiltration (h.W.F x).shiftByNegFirstMoment) (v.realizeFiltration (h.W.F x').shiftByNegFirstMoment) (v.realizeFiltration b')
  have c1 := dist_comm (v.realizeFiltration a') (v.realizeFiltration (h.W.F x).shiftByNegFirstMoment)
  have c2 := dist_comm b' (h.W.F x').shiftByNegFirstMoment
  linarith

theorem matrixBound_25 (y z : h.W.M.F) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval z) :=
  ((h.surjectiveIffValuation p).matrixEqDist y z).1

theorem matrixBound_14 (y z : h.W.M.F) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ conePairing (h.resInProof p y).shiftByNegFirstMoment (h.resInProof p z).shiftByNegFirstMoment := by
  have e := DepSubalgebraEndDegreeDepData.matrixBound_4 (h.res p) y.shiftByNegFirstMoment z.shiftByNegFirstMoment
  rw [DepSubalgebraEndDegreeDepData.resIdentity_6, DepSubalgebraEndDegreeDepData.resIdentity_6] at e
  exact e

end ZeroFreeHalfPlane.Field.TendstoOrderLeOfForallPosLeAddTheory
