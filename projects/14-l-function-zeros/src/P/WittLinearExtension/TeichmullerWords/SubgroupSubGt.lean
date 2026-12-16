module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.CellFunctionalCalculus.CellStabilisers.PolynomialIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.HzkSumZeroIndexTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem powBoundEqOne (D : ℕ) (s : (PrimeFieldClosure p)ˣ) : (X.powBoundInProof_16 0).tor p D s = 1 := by
  apply Units.ext
  rw [MatrixZModCondition.torEqPow, Units.val_one]
  unfold SubfieldActSubgroupZModModulesData.powBoundInProof_16
  rw [comapSubmoduleCellEq (X.measurableSumMeasurablePiApply 0) ((GenerateFromOneDivMulCancelTheory.coeffFinsuppMeasurable p D).map fun i => (s : PrimeFieldClosure p) ^ i)]
  have hf : ((fun a => (s : PrimeFieldClosure p) ^ coeffFinsuppMeasurableId p D a) ∘ natDegreeNeEval 0) = 1 := by
    funext x
    have hl : ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval 0 x = 0 := by
      unfold ArithmeticProofFramework.PrimePowerModules.natDegreeNeEval
      exact Finsupp.sum_zero_index
    have hHzk : ArithmeticProofFramework.PrimePowerModules.coeffFinsuppMeasurableId p D 0 = 0 := by
      unfold ArithmeticProofFramework.PrimePowerModules.coeffFinsuppMeasurableId
      simp
    simp only [Function.comp_apply, hl, hHzk, Pi.one_apply, zpow_zero]
  rw [hf, addIdentityEqOne]

theorem subgroupSubGt {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition (X.powBoundInProof_16 k) p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D i => subgroupSub ((X.powBoundInProof_16 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => subgroupSub ((X.powBoundInProof_16 k).tor p D (t i)) • y D i := by
  have hcomImpl : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.powBoundInProof_16 k').CommuteIsHomogeneousCondition (((X.powBoundInProof_16 (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.powBoundInProof_16 k').CommuteIsHomogeneousCondition ((X.powBoundInProof_16 (-k)).tor p D (t i)).1 := by
      rw [MatrixZModCondition.torEqPow]
      exact X.powBoundInProof_116 k' (-k) _
    exact hc.fderivIdentity
  have hzkImpl := h.mvPolynomialIdentity (u := fun D i => ((X.powBoundInProof_16 (-k)).tor p D (t i))⁻¹) (hcomImpl k)
  have hzk' := (SubfieldActSubgroupZModModulesData.powBoundInProof_180 h).mvPolynomialIdentity (u := fun D i => ((X.powBoundInProof_16 (-k)).tor p D (t i))⁻¹) (hcomImpl (-k))
  have S := SubfieldActSubgroupZModModulesData.powBoundGt hzkImpl hzk' t
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans (S.trans (AtTopCondition.of_eqImpl fun D i => ?_))
  · rw [add_neg_cancel, powBoundEqOne X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end ArtinLSeries.ProjectiveLineCones.HzkSumZeroIndexTheory
