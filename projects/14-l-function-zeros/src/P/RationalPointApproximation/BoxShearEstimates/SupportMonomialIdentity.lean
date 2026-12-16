module

public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.MeasureTheoryBigOperatorsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem supportMonomialIdentity_19 {A : ArithmeticGaussianGeometry} {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : mixedRenamingGroup) (p : ℚ × ℚ) :
    g • ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (x v)) R fun v => BinaryForms.rangeStepIdentity R _).saturatedFiltration.fiber p).shiftByNegFirstMoment =
      ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (g • x v)) R fun v => BinaryForms.rangeStepIdentity R _).saturatedFiltration.fiber p).shiftByNegFirstMoment := by
  have hz : ∀ v, (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (g • x v)) R fun v => BinaryForms.rangeStepIdentity R _).z v =
      FiniteMassSubmoduleSystem.mapFiltration (A.act.hom g) (A.rank_act g Unit)
        ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (x v)) R fun v => BinaryForms.rangeStepIdentity R _).z v) := fun v => by
    show BinaryForms.roundedTruncation R (g • x v) = FiniteMassSubmoduleSystem.mapFiltration (A.act.hom g) (A.rank_act g Unit) (BinaryForms.roundedTruncation R (x v))
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact (PerfectRingInfiniteTheory_2.appCone (A.act.hom g) (A.rank_act g Unit) R (x v)).symm
  rw [BinaryForms.appData (A.act.hom g) (A.rank_act g Unit)
    (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (x v)) R fun v => BinaryForms.rangeStepIdentity R _)
    (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => BinaryForms.roundedTruncation R (g • x v)) R fun v => BinaryForms.rangeStepIdentity R _) rfl hz p,
    GaussianGeometry.arithmeticActionLeftMulMatrix, ← CastRingHomSeparableCondition.psiLeEq]
  rfl

end ArtinLSeries.FamilyOperations.MeasureTheoryBigOperatorsTheory
