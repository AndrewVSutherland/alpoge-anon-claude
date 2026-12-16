module
public import P.RationalPointApproximation.FamilyResidueBounds.DistLePow
public import P.GaussianGeometryEstimates.Ultralimits.OnePointComm

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
export _root_.ArithmeticProofFramework.Ultralimits (triImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem triEqEvalIdentity (x y z : M.F) : triImpl p x y z = evalIdentity_7 p (onePoint_2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePoint_2 K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [onePoint_2, Fin.exists_fin_succ, eq_comm]
  unfold triImpl evalIdentity_7
  convert (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
  have e := fun i => injectiveOnePoint.extend_apply (f := onePoint_2 K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases hvImpl with rfl | rfl | rfl
  · simpa [onePoint_2] using e 0
  · simpa [onePoint_2] using e 1
  · simpa [onePoint_2] using e 2

theorem evalIdentityEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RadialMetricAction.radius (evalIdentity_7 p (onePoint_2 K) ![x, y, z] s) = RadialMetricAction.radius (triImpl p x y z) := by
  rw [triEqEvalIdentity]
  exact evalIdentityIdentity_10 hM p injectiveOnePoint _ s _

theorem triIdentity_2 (W : GaussianGeometry K) (g : subgroupEquiv) (x y z : W.M.F) : g • triImpl p x y z = triImpl p (g • x) (g • y) (g • z) := by
  rw [triEqEvalIdentity, triEqEvalIdentity, evalIdentityIdentity_7 p W g injectiveOnePoint]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem triEqZero : triImpl p (0 : M.F) 0 0 = 0 := by
  unfold triImpl
  simp only [ite_self]
  exact valueEqZero_45 p _ _

theorem triIdentity_4 {n n' x y z : M.F} (hn : L2Filtration.IsOpposite n n') (hx : L2Filtration.PairingsCancelOnSteps n n' x) (hy : L2Filtration.PairingsCancelOnSteps n n' y)
    (hz : L2Filtration.PairingsCancelOnSteps n n' z) (a b c : ℝ≥0) :
    triImpl p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = triImpl p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold triImpl
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have onePointInfinite := sumIdentity_6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at onePointInfinite
  rw [← onePointInfinite]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem topInProof_31 {n n' : M.F} (h : L2Filtration.IsOpposite n n') : L2Filtration.PairingsCancelOnSteps n n' 0 := h.iffStepAddComm.2 (evalIff_2 n n')

theorem triIdentity_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2Filtration.IsOpposite x₁ y₁) (o₂ : L2Filtration.IsOpposite x₂ y₂) (curInProof : L2Filtration.IsOpposite x₃ y₃)
    (keepInProof : L2Filtration.PairingsCancelOnSteps x₂ y₂ x₁) (keepInProof_2 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₁) (keepInProof_3 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₂) :
    triImpl p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : L2Filtration.PairingsCancelOnSteps x₃ y₃ (x₁ ⊞₂ x₂) :=
    curInProof.iffStepAddComm.2 (IdealIndRenameBindData.box curInProof (curInProof.iffStepAddComm.1 keepInProof_2) (curInProof.iffStepAddComm.1 keepInProof_3))
  have s₃ := triIdentity_4 p curInProof keepInProof_2 keepInProof_3 k₃ 1 1 0
  have s₂ := triIdentity_4 p o₂ keepInProof (topInProof_31 o₂) keepInProof 0 1 1
  have s₁ := triIdentity_4 p o₁ (topInProof_31 o₁) (topInProof_31 o₁) (topInProof_31 o₁) 1 0 1
  simp only [one_smul, RadialMetricAction.valueEqZero_3, boxEqTop, xIdentity, triEqZero, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2Filtration.IsOpposite x₁ y₁) (o₂ : L2Filtration.IsOpposite x₂ y₂) (curInProof : L2Filtration.IsOpposite x₃ y₃)
    (keepInProof : L2Filtration.PairingsCancelOnSteps x₂ y₂ x₁) (keepInProof_2 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₁) (keepInProof_3 : L2Filtration.PairingsCancelOnSteps x₃ y₃ x₂)
    (i₁₂ : RadialMetricAction.conePairing x₁ x₂ = 0) (hMatrixEqZero_8 : RadialMetricAction.conePairing x₃ x₁ = 0) (hMatrixEqZero_9 : RadialMetricAction.conePairing x₃ x₂ = 0) :
    RadialMetricAction.radius (triImpl p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (RadialMetricAction.radius x₁ ^ 2 + RadialMetricAction.radius x₂ ^ 2 + RadialMetricAction.radius x₃ ^ 2) := by
  rw [triIdentity_6 p o₁ o₂ curInProof keepInProof keepInProof_2 keepInProof_3]
  have e : RadialMetricAction.conePairing x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [IdealIndRenameBindData.matrixIdentity_15 curInProof ((curInProof.iffStepAddComm.1 keepInProof_2).smul 2) ((curInProof.iffStepAddComm.1 keepInProof_3).smul 2),
      matrixIdentity_2, matrixIdentity_2, hMatrixEqZero_8, hMatrixEqZero_9]
    simp
  rw [powEqMatrix, powEqMatrix, matrixIdentity _ ((2 : ℝ≥0) • x₃), matrixIdentity_4 2 x₃, e, matrixIdentity_9, i₁₂,
    valuationIdentity_3, valuationIdentity_3, valuationIdentity_3]
  push_cast
  ring

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
