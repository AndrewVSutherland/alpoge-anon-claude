import P.PadicFrobeniusMethod.EffectiveInputBounds.SubmoduleMatrixCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.EvalGt
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.IdealInclusionFactorial
import P.PureShimuraBounds.EffectiveWitnesses.CardMatrix
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MemOffDiagDetNeZeroOfLeftInverse
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RelativeInequalityAt
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.DetMatrixCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.MatrixTopCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions PureShimuraBounds.Y
variable [MvPolynomialCarrier_2]
class filterInProof_5 : Prop where
  env : ∀ S, TopMatrixCondition S
  cardDistinct : ∀ S, SpecialClosureComplexity.MatrixDepGtCondition_2 S
  finsuppLapply_3 : SpecialClosureComplexity.MatrixSubringCondition_20
  ch : E.MatrixTopCondition_2
  hd : AnalyticAtFderivCondition_3
  mvPowerSeriesDegree : SubmoduleMatrixCondition_10
  gen : SubmoduleMatrixCondition_15
  hb : ∀ S, TopLieCondition S
  cn : EvalNodalAtNodeSpectralNormEqNormTheory.BinaryPolynomialTopCondition
  rangeLeStar : EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition
  ce : EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition_2
namespace endInProof
theorem valuationIdentityForAllData (o : PowerSeriesExpansions.SubmoduleMvPowerSeriesCondition) : SubmoduleMatrixCondition_13 := fun s a => natDegreeNeEval_2 9 (o s a) fun R b h => MvPowerSeriesSliceCondition.matrixHK s R b h a
theorem valuationIdentity_10 (o : PowerSeriesExpansions.NumberFieldValuationSubringCondition) : SubmoduleMatrixCondition_14 := fun s => matrixGt_32 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := EvalMonomialProdPUnitTheory.evalGtBound (EvalMonomialProdPUnitTheory.bindEqAdd K.ForAllDataInProof.intermediateFieldInProof_10 K.ForAllDataInProof.affineHeightImpl aevalIff_2) s b (s.hH.2.1 ▸ h); ⟨c, a, r, ValInvImpTheory.up d, e⟩
theorem powGtAddGt (_ : PowerSeriesExpansions.MatrixConditionSubringCondition) : MatrixSubringCondition_22 := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), EvalMonomialProdPUnitTheory.powGt_59 d J⟩
theorem addGtAevalIdentity (_ : PowerSeriesExpansions.FiniteDimensionalNumberField_2) : MatrixSubringCondition_38 := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), EvalMonomialProdPUnitTheory.addGt_90 n⟩
theorem topEquivFin (o : IntegralBoundCenCondition) : SubalgebraStdCondition := fun n l H σ => natDegreeNeEval_2 9 (o n l H σ) fun R b h => TotalDegreeOneMemRangeSuccIffTheory.idealInclusionFactorial o n l H σ R b h.2.2
theorem aevalIdentity_4 (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : MatrixSubringCondition_17 := fun D => .intro (gam_2 D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold gam_2 subalgebraMatrixOfReal cardInProof_2 EvalMatrixSingleCondition.K; infer_instance) (EffectiveWitnesses.aevalIdentity_4 auImpl D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end endInProof
end PureShimuraBounds.EffectiveWitnesses
