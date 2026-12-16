import P.BombieriLangHeights.DivisorialModels.ComputableCondition
import P.BombieriLangHeights.DivisorialModels.JumpGt
import P.PointedCurveHeights.RootDifferenceHeights.Filter
import P.PointedCurveHeights.RootDifferenceHeights.AddSubmonoid
import P.BombieriLangHeights.DivisorialModels.SchemeSetting2

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds Arithmetic.V.EffectiveForm

theorem computableCondition_21 (p : BirationalData) (s : BoundCondition) (formsImpl : BasisDerivationCondition) : ComputableCondition_49 := by
  have c := CurvesImpl.filterInProof_2
  have h := (jumpGt p s univIdentity_4 c.finitePlace_8 (c.finitePlace_11 hrootsInjective univIdentity_4
    (pointsCondition_2 hrootsInjective univIdentity_4) c.finitePlace_8 (c.finitePlace_9 hrootsInjective)
    (c.finitePlace_7 hrootsInjective) c.curvesInProof) formsImpl (G := DivisorialModels.finrankBound_6)
    (Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hconstJumpBaseHG.1.valuationConditionEffectiveForm 3) fun _ => le_rfl).1 DivisorialModels.localResolutionDataNeZero.2.2.1
  have eq : effectiveFormJump_6 = jump^[11] DivisorialModels.finrankBound_6 := by
    rw [effectiveFormJump_6, DivisorialModels.finrankBound_6, V.EffectiveLogDerivatives.jumpAck, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact AddAddOneLeAckFactorTheory.locInProof_2.computablePredGtPrime _ ih
  rw [ComputableCondition_49, eq]
  exact ⟨all _ DivisorialModels.localResolutionDataNeZero.2.1 11, h _ fun _ => le_rfl⟩

end Arithmetic.MilnorWood.TupleHeightInequality
