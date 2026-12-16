import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.NumberFieldAbc.NumberFieldGaussianGeometry.AevalEqCoeff
import P.NumberFieldAbc.NumberFieldGaussianGeometry.IsDedekindDomainLePadicValInt
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PrimeLift
import P.NumberFieldAbc.NumberFieldGaussianGeometry.Closed
import P.LocalDegreesAtPrimes.ImageDefectSums.MeasureBox
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesForm
import P.AbcPolynomialMethod.AllDegreesAbcConstants.ArithmeticAllDegreesForm
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal
import P.AbcPolynomialMethod.AbcStatements.NumberFieldLogarithmicRadical
import P.NumberFieldHouses.RestrictionOfScalars.InequalityFixedDegree
import P.AbcPolynomialMethod.AllDegreesAbcConstants.TowerGt
import P.AbcPolynomialMethod.TowerConstants.Below
import P.LocalDegreesAtPrimes.ImageDefectBasics.FrobBGtSubAnti
import P.NumberFieldAbc.RingOfIntegersGenerators.DualValue
import P.GaussianGeometryMethod.AllDegreesFormSteps.Filter

namespace Arithmetic.AllDegreesForm.BoundedDegree
open ArithmeticProofFramework

theorem boundedDegreeResRed_2 : KeepKeepData.NumberFieldOrderReductionCondition := fun F _ _ T s m J hyp one hJImpl =>
  GaussianGeometryMethod.BoundedDegreeImpl.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempty_arithmeticGaussianGeometry_of_binaryModel))
      GaussianGeometryMethod.BoundedDegreeImpl.frobBGtSubAnti
    GaussianGeometryEstimates.measureBox
    (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) finrankFinrankPos_4 dualValue
        (arithmeticAllDegreesForm_16 ModFibreTransportBotData.arithmeticAllDegreesForm_15)
    GaussianGeometryMethod.BoundedDegreeImpl.evalEqPow GaussianGeometryMethod.BoundedDegreeImpl.filterInProof_2 F T s m J hyp one
        (by rwa [GaussianGeometryMethod.BoundedDegreeImpl.logFinrank_9, add_comm])

theorem inequalityFixedDegree : InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have := KeepKeepData.towerInProof_6 boundedDegreeResRed_2 t F x h₀ h₁
  rwa [KeepKeepData.existsLogCard, add_comm _ (cfInProof F)] at this

theorem abcStatementGt : AbcStatementRelativeInequalityAt_4 fun t => AbcStatement.tower 2 (2 ^ 16 * (t + 2)) :=
  KeepKeepData.towerGt boundedDegreeResRed_2

theorem linLtOrGe : NumberFieldLogarithmicRadical_3 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : AbcStatement.tower 2 (2 ^ 16 * (t + 2)) ≤ AbcStatement.tower 3 (2 ^ 13 * (t + 2)) :=
    E.LamIdentityAbcStatementCondition.monotoneTower 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ AbcStatement.tower 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (KeepKeepData.towerInProof_6 boundedDegreeResRed_2 t F x h₀ h₁).trans (add_le_add le_rfl
    (((KeepKeepData.logBound_18 _ F).2.1 _ _ C).trans ((KeepKeepData.logBound_18 _ F).2.2.2.1 _ _ e)))
  rwa [KeepKeepData.existsLogCard, add_comm _ (cfInProof F)] at this

end Arithmetic.AllDegreesForm.BoundedDegree
