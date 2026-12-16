module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import P.Framework.SubmoduleSystems.MeasuredSystems.UltrafilterSubmoduleSystemProduct
import P.Framework.SubmoduleSystems.CAT0Geometry.FinrankBoundEqMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem matrixBound_20 (x : L2Filtration L) (S T : L) :
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement T) x ≤ conePairing (ofLatticeElement (S ⊔ T)) x + conePairing (ofLatticeElement (S ⊓ T)) x :=
  InfEqLeftStepTheory.matrixBound_20 x S T
theorem degIdentityTopIdentityGt (z x : L2Filtration L) : conePairing z x = integratedDegree (fun S => conePairing (ofLatticeElement S) x) z :=
  InfEqLeftStepTheory.degIdentityTopIdentityGt z x
theorem topIdentity_3 (x : L2Filtration L) : conePairing (ofLatticeElement ⊤) x = x.firstMoment := InfEqLeftStepTheory.topIdentity_3 x
theorem matrixTopIdentity (S T : L) (x : L2Filtration L) :
    |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| ≤ radius x * √(RealValuedLattice.rankDistance S T) :=
  InfEqLeftStepTheory.matrixTopIdentity S T x
theorem matrixBound_49 (S : L) {x y : L2Filtration L} (h : x ≤ y) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement S) y :=
  InfEqLeftStepTheory.matrixBound_49 S h
theorem cardBound_15 {x y : L2Filtration L} (h : x ≤ y) : x.firstMoment ≤ y.firstMoment := by
  rw [← topIdentity_3, ← topIdentity_3]
  exact matrixBound_49 ⊤ h
theorem xEqY_7 {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y :=
  InfEqLeftStepTheory.xEqY_7 h hm
theorem sLeStep_2 (x : L2Filtration L) (a : ℝ) (S : L) :
    conePairing (ofLatticeElement S) x - a * val S ≤ conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ∧
    (conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ≤ conePairing (ofLatticeElement S) x - a * val S → S ≤ x.step a) :=
  InfEqLeftStepTheory.sLeStep_2 x a S

theorem IsOpposite.symm {x x' : L2Filtration L} (h : IsOpposite x x') : IsOpposite x' x :=
  show x' ⊞₂ x = 0 from (boxMidIdentityEq x' x).trans h
theorem IsOpposite.smul {x x' : L2Filtration L} (h : IsOpposite x x') (a : ℝ≥0) : IsOpposite (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from valueEqZero_12 h a
theorem IsOpposite.castGtNeSec {x x' : L2Filtration L} (h : IsOpposite x x') : x'.rankMeasure = x.rankMeasure.map Neg.neg :=
  InfEqLeftStepTheory.negIdentity h
theorem IsOpposite.eNNRealLeBall {x x' : L2Filtration L} (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := InfEqLeftStepTheory.negIdentityIntegralMapEq h
theorem IsOpposite.isComplLinearMap {x x' : L2Filtration L} (h : IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := InfEqLeftStepTheory.isComplStep_2 h ha
theorem IsOpposite.isComplMemIoi {x x' : L2Filtration L} (h : IsOpposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := InfEqLeftStepTheory.isComplMemIoi_2 h a
theorem matrixInProof_166 {x x' : L2Filtration L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := InfEqLeftStepTheory.matrixInProof_166 hD h
theorem IsOpposite.comp {x x' : L2Filtration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ)
    (hφ' : PrimesPminLogPminData fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := InfEqLeftStepTheory.measurableMono h φ hφ hφ'
theorem IsOpposite.matrixNonpos {x x' : L2Filtration L} (h : IsOpposite x x') (z : L2Filtration L) : conePairing z x + conePairing z x' ≤ 0 :=
  matrixNonpos_2 h z
theorem IsOpposite.sEqStep {x x' : L2Filtration L} (h : IsOpposite x x') (z : L2Filtration L) :
    PairingsCancelOnSteps x x' z ↔ conePairing z x + conePairing z x' = 0 :=
  InfEqLeftStepTheory.sEqStep h z
theorem IsOpposite.iffStepAddComm {x x' : L2Filtration L} (h : IsOpposite x x') {z : L2Filtration L} : PairingsCancelOnSteps x x' z ↔ IdealIndRenameBindData x x' z :=
  h.sEqStep z
theorem IsOpposite.sEqStep_2 {x x' : L2Filtration L} (h : IsOpposite x x') (S : L) : PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := InfEqLeftStepTheory.sEqStep_2 h S
theorem PairingsCancelAt.symm {x x' : L2Filtration L} {S : L} (h : PairingsCancelAt x x' S) : PairingsCancelAt x' x S :=
  show conePairing (ofLatticeElement S) x' + conePairing (ofLatticeElement S) x = 0 from (add_comm _ _).trans h
theorem PairingsCancelOnSteps.symm {x x' z : L2Filtration L} (h : PairingsCancelOnSteps x x' z) : PairingsCancelOnSteps x' x z := fun a => (h a).symm
theorem IsOpposite.supClosedInclusion {x x' : L2Filtration L} (h : IsOpposite x x') : PairingsCancelAt x x' ⊥ ∧ PairingsCancelAt x x' ⊤ ∧
    SupClosed {S | PairingsCancelAt x x' S} ∧ InfClosed {S | PairingsCancelAt x x' S} ∧
    RealValuedLattice.isAlgClosedIsLocalRing {S | PairingsCancelAt x x' S} ⊆ {S | PairingsCancelAt x x' S} := InfEqLeftStepTheory.supClosedInclusion h
theorem IsOpposite.shiftConst {x x' : L2Filtration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ)
    (hφ' : PrimesPminLogPminData fun a => -φ (-a)) {S : L} (hS : PairingsCancelAt x x' S) :
    PairingsCancelAt (L2Filtration.comp φ hφ x) (L2Filtration.comp _ hφ' x') S :=
  InfEqLeftStepTheory.shiftConst h φ hφ hφ' hS
section Shift
variable {n n' x y z : L2Filtration L} (h : IsOpposite n n')
include h
theorem IsOpposite.constSmul : PairingsCancelOnSteps n n' n := h.iffStepAddComm.2 (matrixIdentitySmul h)
theorem IsOpposite.constSmulConst : PairingsCancelOnSteps n n' n' := h.iffStepAddComm.2 (matrixIdentitySmul h.symm).symm
theorem IsOpposite.constInProof_4 (c : ℝ) : PairingsCancelOnSteps n n' (const c) := by
  refine (h.sEqStep _).2 ?_
  rw [matrixEqMul, matrixEqMul, h.eNNRealLeBall]
  ring
theorem IsOpposite.smulStep (hx : PairingsCancelOnSteps n n' x) (a : ℝ≥0) : PairingsCancelOnSteps n n' (a • x) :=
  h.iffStepAddComm.2 ((h.iffStepAddComm.1 hx).smul a)
theorem IsOpposite.stepInProof (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : PairingsCancelOnSteps n n' (x ⊞₂ y) :=
  h.iffStepAddComm.2 ((h.iffStepAddComm.1 hx).box h (h.iffStepAddComm.1 hy))
theorem IsOpposite.smulStepCondition_2 : IsCompleteCAT0.IsClosedConvexNonempty {z | PairingsCancelOnSteps n n' z} := by
  rw [show {z | PairingsCancelOnSteps n n' z} = {z | IdealIndRenameBindData n n' z} from Set.ext fun _ => h.iffStepAddComm]
  exact isClosedProjIdentity h
theorem IsOpposite.smulStepCondition (hx : PairingsCancelOnSteps n n' x) (a : ℝ≥0) : PairingsCancelOnSteps (a • n) (a • n') x :=
  (h.smul a).iffStepAddComm.2 ((h.iffStepAddComm.1 hx).stepCondition a)
theorem IsOpposite.xIdentity_4 (hx : PairingsCancelOnSteps n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.iffStepAddComm.1 hx).equivEqZero h
theorem IsOpposite.matrixIdentity_15 (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : conePairing n (x ⊞₂ y) = conePairing n x + conePairing n y :=
  (h.iffStepAddComm.1 hx).matrixIdentity_15 h (h.iffStepAddComm.1 hy)
theorem IsOpposite.matrixBound (hx : PairingsCancelOnSteps n n' x) (hz : PairingsCancelOnSteps n n' z) : conePairing z (x ⊞₂ n) = conePairing z x + conePairing z n :=
  (h.iffStepAddComm.1 hx).matrixBound h (h.iffStepAddComm.1 hz)
theorem IsOpposite.distBound (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.iffStepAddComm.1 hx).distBound h (h.iffStepAddComm.1 hy)
theorem IsOpposite.elimShiftEq (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.iffStepAddComm.1 hx).elimInProof h (h.iffStepAddComm.1 hy)
end Shift
theorem IsOpposite.equivEqZero {x x' z z' : L2Filtration L} (h : IsOpposite x x') (hz : PairingsCancelOnSteps x x' z) (hz' : PairingsCancelOnSteps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.xIdentity_4 hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.xIdentity_4 hz'

section shiftInProof_8
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem matrixIdentity_18 (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ∧ radius (mapRankPreserving f hvImpl ht x) = radius x :=
  InfEqLeftStepTheory.matrixIdentity_18 f hvImpl ht x y
theorem lipschitzWithMkOneEq (t : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (t • x) = t • mapRankPreserving f hvImpl ht x := by
  rw [arithmeticActionLeftMulMatrix, arithmeticActionLeftMulMatrix, evalIffIdentity_8]
theorem valueEqZero_47 : mapRankPreserving f hvImpl ht 0 = 0 := by
  simp only [constIdentity_2, constIdentity_6]
theorem lipschitzWithInProof : LipschitzWith 1 (mapRankPreserving f hvImpl ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := matrixIdentity_18 f hvImpl ht x y
  have hy := (matrixIdentity_18 f hvImpl ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [integrableOnEqIoi, integrableOnEqIoi, hx, hy]
  linarith
theorem distIdentity_50 {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y) :
    dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  have hx := (matrixIdentity_18 f hvImpl ht x y).2
  have hy := (matrixIdentity_18 f hvImpl ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [integrableOnEqIoi, integrableOnEqIoi, hx, hy, h]
theorem lipschitzWithMatrixEq {x y : L2Filtration L}
    (h : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  boxMidEq (lipschitzWithInProof f hvImpl ht) (lipschitzWithMkOneEq f hvImpl ht) h
theorem distIdentityEq (x y : L2Filtration L) (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitzWithMatrixEq f hvImpl ht (distIdentity_50 f hvImpl ht h)
theorem distEq {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ≤ conePairing x y) :
    jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y :=
  InfEqLeftStepTheory.distEq f hvImpl ht h
theorem IsOpposite.isometryOfDistEq {x x' : L2Filtration L} (h : IsOpposite x x')
    (e : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht x') = dist x x') :
    IsOpposite (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht x') := by
  show L2Filtration.mapRankPreserving f hvImpl ht x ⊞₂ L2Filtration.mapRankPreserving f hvImpl ht x' = 0
  rw [← lipschitzWithMatrixEq f hvImpl ht e, show x ⊞₂ x' = 0 from h, valueEqZero_47]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem isometryInProof_4 : Isometry (mapRankPreserving f hvImpl ht) :=
  Isometry.of_dist_eq fun x y => distIdentity_30 f hvImpl ht hi x y
theorem matrixIdentity_92 (x y : L2Filtration L) : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y :=
  matrixIdentity_120 (isometryInProof_4 f hvImpl ht hi) (valueEqZero_47 f hvImpl ht) x y
theorem matrixMatrixIdentityEq_2 (x y : L2Filtration L) : jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y :=
  distEq f hvImpl ht (matrixIdentity_92 f hvImpl ht hi x y).le
theorem rangeStepEq_2 (x y : L2Filtration L) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitzWithMatrixEq f hvImpl ht (distIdentity_30 f hvImpl ht hi x y)
theorem rangeEqStep_2 : Set.range (mapRankPreserving f hvImpl ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  InfEqLeftStepTheory.rangeEqStep_2 f hvImpl ht hi
end shiftInProof_8
theorem distBound_67 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ) (hvImpl ht hb) (x y : L2Filtration L) :
    dist (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) ≤ √C * dist x y :=
  InfEqLeftStepTheory.distBound_67 f C hvImpl ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem lipschitzWithFinrankBound (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (finrankBound b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (distBound_67 (isLocalRingResidueField b a) 1 (subLeMul_5 b a) _ _ x y).trans (by simp)
theorem finrankBoundEqMatrix (b a : L) [Fact (b ≤ a)] (x : L2Filtration L) :
    (finrankBound b a x).firstMoment = conePairing (ofLatticeElement a) x - conePairing (ofLatticeElement b) x :=
  InfEqLeftStepTheory.finrankBoundEqMatrix x
theorem maxBound_4 {x y : L2Filtration L} (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.rankMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).rankMeasure :=
  InfEqLeftStepTheory.maxBound_4 h c
end L2Filtration

end ArithmeticProofFramework
