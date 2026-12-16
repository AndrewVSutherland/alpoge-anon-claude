import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem cardPosIdentity_2 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (T : A.M.Sub Unit) :
    A.toMassActSubmoduleSystemChainData.actFiltration g (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement (A.cardPos_2 g T) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [A.toMassActSubmoduleSystemChainData.stepEqAct]
  simp only [L2Filtration.stepEqBot_2]
  split_ifs <;> simp [SubmoduleMaskElimMaskData.cardPos_2]

private theorem natAbsEq {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (y : A.M.F) :
    A.toMassActSubmoduleSystemChainData.actFiltration g y.shiftByNegFirstMoment = (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment := by
  show A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment)) =
    (A.toMassActSubmoduleSystemChainData.actFiltration g y).shift (-(A.toMassActSubmoduleSystemChainData.actFiltration g y).firstMoment)
  rw [A.toMassActSubmoduleSystemChainData.natAbsIdentity_3, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]

private theorem sIdentity_38 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (S : A.M.Sub Unit) : A.cardPos_2 g (A.cardPos_2 g⁻¹ S) = S := by
  simp only [SubmoduleMaskElimMaskData.cardPos_2]
  rw [← A.arithmeticActionImpl.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticActionImpl.one]

theorem hxSub : DepConditionHeightTransferCondition_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K mapDomainEqDegree hS hK hp hJImpl hc hx' hU hL hg
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have extInProof_4 : A.cardPos_2 g (A.cardPos_2 g⁻¹ S) = S := sIdentity_38 g S
  have hArithmeticActionIdentity_2 : A.SubGenBotBotMemCases (A.cardPos_2 g⁻¹ S) := hS.arithmeticActionImpl g⁻¹
  have univPiFinset := (mapDomainEqDegree.fromColsBound q p S K hS hK).2
  have hInlIdentity_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrIdentity_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXIdentity_3 := hL K
  have hCardPosIdentity := hL (A.cardPos_2 g⁻¹ S)
  have hEvalIdentityIdentity_3 := (mapDomainEqDegree.inv q g p).1 _ hArithmeticActionIdentity_2
  have hEvalIdentityIdentity_2 := (mapDomainEqDegree.inv q g Λ).1 _ hArithmeticActionIdentity_2
  rw [extInProof_4] at hEvalIdentityIdentity_3 hEvalIdentityIdentity_2
  have hgp : (A.natDegreeNeEval_2 q).integralIdentity (g • p) = 0 := by rw [(A.integralIdentityIdentity_3 q g p).1]; exact hp
  have t2 := (mapDomainEqDegree.evalBoundInProof q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement T) x - val T * x.firstMoment := fun T => by
    rw [L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq]
  have hMatrixIdentity_30 : conePairing (L2Filtration.ofLatticeElement (A.cardPos_2 g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement S) (g • x) - val S * x.firstMoment := by
    rw [← A.toMassActSubmoduleSystemChainData.matrixIdentity_34 g, natAbsEq, natAbsEq, cardPosIdentity_2, extInProof_4, L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq,
      A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]
    rfl
  have existsDerivation_6 := L2Filtration.matrixLeMul_2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2Filtration.mulLeMatrix_2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matrixLeDist (L2Filtration.ofLatticeElement S) x' x
  have n2Impl := matrixLeDist (L2Filtration.ofLatticeElement (S ⊓ K)) x x'
  have toNNRealSubmodule := matrixLeDist (L2Filtration.ofLatticeElement S) x (g • x)
  have b1Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm S
  have b2Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm (S ⊓ K)
  have d1 : radius (L2Filtration.ofLatticeElement S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have d2 : radius (L2Filtration.ofLatticeElement (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2Impl
  have d3 : radius (L2Filtration.ofLatticeElement S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have hmodImpl : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment = val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, RealValuedLattice.val_sup_add_val_inf]
  have hrel := RealValuedLattice.relEqSub_2 S K
  have hB : conePairing (L2Filtration.ofLatticeElement (S ⊔ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment + conePairing (L2Filtration.ofLatticeElement (S ⊓ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment - conePairing (L2Filtration.ofLatticeElement K).shiftByNegFirstMoment x.shiftByNegFirstMoment -
      conePairing (L2Filtration.ofLatticeElement (A.cardPos_2 g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ c * RealValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixIdentity_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJImpl
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
