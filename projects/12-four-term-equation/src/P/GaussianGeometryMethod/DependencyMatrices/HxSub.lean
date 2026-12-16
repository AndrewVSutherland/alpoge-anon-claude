import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

private theorem cardPosIdentity_2 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (T : A.M.Sub Unit) :
    A.toGaussianGeometry.actFiltration g (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement (cardPos_2 A g T) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [A.toGaussianGeometry.stepEqAct]
  simp only [L2Filtration.stepEqBot_2]
  split_ifs <;> simp [cardPos_2]

private theorem natAbsEq {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    A.toGaussianGeometry.actFiltration g y.shiftByNegFirstMoment = (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment := by
  show A.toGaussianGeometry.actFiltration g (y.shift (-y.firstMoment)) =
    (A.toGaussianGeometry.actFiltration g y).shift (-(A.toGaussianGeometry.actFiltration g y).firstMoment)
  rw [A.toGaussianGeometry.natAbsIdentity_3, A.toGaussianGeometry.subgroupEquivMatrixEq]

private theorem sIdentity_38 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (S : A.M.Sub Unit) : cardPos_2 A g (cardPos_2 A g⁻¹ S) = S := by
  simp only [cardPos_2]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem hxSub : DepConditionHeightTransferCondition_7 := by
  intro varArithmetic A d J c toFunFinsupp eL eg q Λ p g x x' S K hS hK hp hJImpl hc hx' hU hL hg
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have extInProof_4 : cardPos_2 A g (cardPos_2 A g⁻¹ S) = S := sIdentity_38 g S
  have hArithmeticActionIdentity_2 : A.IsStepGenerated (cardPos_2 A g⁻¹ S) := hS.arithmeticActionImpl g⁻¹
  have univPiFinset := (varArithmetic.exact.univPiFinset A d q p S K hS hK).2
  have hInlIdentity_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrIdentity_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXIdentity_3 := hL K
  have hCardPosIdentity := hL (cardPos_2 A g⁻¹ S)
  have hEvalIdentityIdentity_3 := (varArithmetic.exact.t1 A d q g p).2.1 _ hArithmeticActionIdentity_2
  have hEvalIdentityIdentity_2 := (varArithmetic.exact.t1 A d q g Λ).2.1 _ hArithmeticActionIdentity_2
  rw [extInProof_4] at hEvalIdentityIdentity_3 hEvalIdentityIdentity_2
  have hgp : (A.pl q).integralIdentity (g • p) = 0 := by rw [(A.integralIdentityIdentity_3 q g p).1]; exact hp
  have t2 := (varArithmetic.exact.t2 A d q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement T) x - val T * x.firstMoment := fun T => by
    rw [L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq]
  have hMatrixIdentity_30 : conePairing (L2Filtration.ofLatticeElement (cardPos_2 A g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement S) (g • x) - val S * x.firstMoment := by
    rw [← A.toGaussianGeometry.matrixIdentity_34 g, natAbsEq, natAbsEq, cardPosIdentity_2, extInProof_4, L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq,
      A.toGaussianGeometry.subgroupEquivMatrixEq]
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
      conePairing (L2Filtration.ofLatticeElement (cardPos_2 A g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ c * RealValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixIdentity_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJImpl
  linarith

end Arithmetic.E.RuleSystemTransfer
