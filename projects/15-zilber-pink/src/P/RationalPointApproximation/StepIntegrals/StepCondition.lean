module

public import P.RationalPointApproximation.StepIntegrals.PrimesSubCondition
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ValuationSubringOverCondition_2
open ArithmeticProofFramework Filter Topology

def StepCondition_8 (A : ArithmeticGaussianGeometry) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.stepSubspaces

theorem stepCondition_15 {A : ArithmeticGaussianGeometry} {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : StepCondition_8 A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem StepCondition_8.natAbsInProof {A : ArithmeticGaussianGeometry} {y : A.M.F} (h : StepCondition_8 A y) (c : ℝ) :
    StepCondition_8 A (y.shift c) :=
  fun a => h (a - c)

theorem StepCondition_8.inlBound {A : ArithmeticGaussianGeometry} {y : A.M.F} (h : StepCondition_8 A y) (δ θ : ℝ) (hδ : 0 < δ) :
    StepCondition_8 A (y.discretize δ θ hδ) :=
  fun a => h _

theorem StepCondition_8.inlConditionLeDist {A : ArithmeticGaussianGeometry} {y : A.M.F} (h : StepCondition_8 A y) (R : ℝ≥0) : StepCondition_8 A (y.truncate R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.stepSubspaces
  split_ifs
  · exact A.subMembership_2
  · exact h a
  · exact A.subMembership_3

theorem rangeStrictBound {A : ArithmeticGaussianGeometry} (hm : totalRank (A.M.Sub Unit) = 1) {y : A.M.F} (h : StepCondition_8 A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ StepCondition_8 A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (L2Filtration.tendstoGtDist_2 (y.discretize (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.discretize (ε / 2) 0 hδ).truncate n, L2Filtration.rangeInlBound y 0 hδ n, (h.inlBound _ _ _).inlConditionLeDist _, ?_⟩
  have h1 : dist y (y.discretize (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using L2Filtration.distLeMul (θ := 0) hδ y
  calc dist y ((y.discretize (ε / 2) 0 hδ).truncate n)
      ≤ dist y (y.discretize (ε / 2) 0 hδ) + dist (y.discretize (ε / 2) 0 hδ) ((y.discretize (ε / 2) 0 hδ).truncate n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end ZeroFreeHalfPlane.ValuationSubringOverCondition_2
