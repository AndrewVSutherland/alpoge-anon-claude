import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData

open NumberField AlgebraicNumberSetting
variable {K : snocLast}

def RankMatrixCondition.mulEqSubring {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) : Subgroup (DualCondition K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev RankMatrixCondition.IsAlgebraicValuationCondition {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (g : DualCondition K) : Prop := SubalgebraMatrixCondition E.e 1 g.1

variable [NumberField K]
end AllData
