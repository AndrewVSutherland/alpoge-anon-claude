module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.DistLeMulRedTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {y z : h.W.M.F}

theorem resIdentity_5 (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : h.resInProof p (h.W.actFiltration g y) = (h.A.res p.1.P).actFiltration g (h.resInProof p y) := by
  apply L2Filtration.ext; funext a
  simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2, GaussianGeometry.stepEqAct]
  rw [h.finrankBoundEqPolynomialIdentity, h.finrankBoundEqPolynomialIdentity]
  exact h.polynomialIdentityEqFinrankBound p.1.P p.2 p.1.ι g _

theorem resIdentity_2 (y : h.W.M.F) : (h.resInProof p y).firstMoment = y.firstMoment ∧ radius (h.resInProof p y) = radius y := by
  exact ⟨L2Filtration.measurableSndEq (h.res p).red (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop y,
    (L2Filtration.InfEqLeftStepTheory.matrixIdentity_18 (h.res p).red (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop y y).2⟩

theorem distBound_3 (y z : h.W.M.F) : dist (h.resInProof p y) (h.resInProof p z) ≤ dist y z := by
  unfold SubmoduleMaskElimMaskData.resInProof DepSubalgebraEndDegreeDepData.resInProof
  simpa using (L2Filtration.lipschitzWithInProof (h.res p).red (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop).dist_le_mul y z

theorem stepConditionRes {δ R : ℝ} :
    (StepCondition y R → StepCondition (h.resInProof p y) R) ∧ (StepStepConditionCondition y δ R → StepStepConditionCondition (h.resInProof p y) δ R) := by
  exact ResidueGeometry.stepCondition_6 (h.res p).red (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop

theorem resIdentity_8 (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) : h.resInProof p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply L2Filtration.ext; funext a
  simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  rw [h.hStepIdentity x a hx, h.finrankBoundEqPolynomialIdentity, h.hRedIdentity p.1.P p.2 p.1.ι, ← h.A.resIdentity_8 p.1.P hx, ArithmeticGaussianGeometry.resEqRed]

end ZeroFreeHalfPlane.Field.DistLeMulRedTheory
