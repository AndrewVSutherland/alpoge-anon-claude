module
public import P.GaloisGeometryBaseChange.ResidueStepBounds.AevalIdentity
import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.RedResTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem aevalIdentityEqSuppLog (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F)
    (spanUniv_33 : ∀ p, (u p).firstMoment = 0) {y : h.W.M.F} (hy : h.RangeStepCondition y) :
    ∫ a, aevalIdentity_3 h ν s u (y.step a) = -h.suppLog ν y + ∑ p ∈ s, h.logCard p * conePairing (h.resInProof p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (y.step a)) (ν.n p).pt.1 := fun p =>
    L2Filtration.integrableGtStep_3 hfin (fun S => (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize S) (ν.n p).pt.1)
      (by rw [GeometryPlace.subEqBot]; exact ClosedSubmoduleSystem.subEqZero_2 (ν.n p).pt.2)
      (by rw [GeometryPlace.subIdentity_2, ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.integralIdentityIdentity_10 (ν.n p).pt.2]; exact ν.integralIdentity p)
  have hstepImpl : ∀ p a, (h.resInProof p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  have hip : ∀ p, Integrable fun a => conePairing (L2Filtration.ofLatticeElement ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [hstepImpl, spanUniv_33] using L2Filtration.integrableGtStep_2 (h.resInProof p y) (u p)
  have hMatrixIdentity_72 : ∀ p, conePairing (h.resInProof p y) (u p) = ∫ a, conePairing (L2Filtration.ofLatticeElement ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [L2Filtration.integrableEqStep]; simp [hstepImpl, spanUniv_33]
  have hbeqImpl : ∀ p, (h.surjectiveIffValuation p).b y (ν.n p) =
      ∫ a, (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.surjectiveIffValuation p).grpOverIdentity_2 y hfin _ (ν.integralIdentity p)
  have hd := Ext.integrableGtStep_7 h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.logCard p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.logCard p)
  have hdB : Integrable fun a => h.onePoint (y.step a) +
      ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [aevalIdentity_3]
  rw [integral_add hdB hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.logCard p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.logCard p)]
  simp only [integral_const_mul, ← hbeqImpl, ← hMatrixIdentity_72, SubmoduleMaskElimMaskData.suppLog, Ext.heightImpl]
  ring

end ZeroFreeHalfPlane.Field.RedResTheory
