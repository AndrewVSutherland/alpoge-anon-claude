import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldMemAdjoinSimple
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Polynomial IntermediateField NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction natDegreeBound)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)
open Top.TopAdjoinIUnionTheory
variable {k E : dualNumber} {σ τ : valuationSubringArithmeticAction} {p : ℕ} {v : MatrixSubmoduleArithmeticAction p}
theorem matrixGtSubmoduleMatrix (E : dualNumber) [FiniteDimensional ℚ E] : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 E) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun N => 0 < N ∧ ∀ σ : valuationSubringArithmeticAction, submoduleMatrix_2 E (σ ^ N) :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 1 (submoduleMatrixPos E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, PureShimuraBounds.ValInvImpTheory.traceEqZero (j := 0) b l, r.factorial_pos, e ▸ PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries.intermediateFieldMemAdjoinSimple r z a⟩
end PureShimura.SpecialPointFrobenius
