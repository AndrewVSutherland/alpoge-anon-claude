import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition3
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.E Arithmetic.modularFormCard

theorem coeffIdentityComputable_2 : ArithmeticCondition_324 := by
  have hC := coeffIdentityComputable_3 primrecUnpaired coeffIdentityPrimrec
  refine ⟨(computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffIdentity (coeffMemW (computableGtC 100000) Computable.id) (computableGtC 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have hmqImpl : Computable (constantM D P) :=
    (hP.comp (coeffMemW (coeffMemW (computableGtC 2) Computable.id) (hD.comp (coeffMemW (computableGtC 20) (computableGtPow Computable.id (computableGtC 4)))))).of_eq
      fun k => rfl
  have hcqImpl : Computable (constantC (constantM D P)) := (coeffMemW (coeffIdentity (hmqImpl.comp hC) (computableGtC 1)) hC).of_eq fun k => rfl
  exact (computableGtPow (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow Computable.id (computableGtC 8)))
    (coeffIdentity (hcqImpl.comp (coeffMemW (computableGtC 1000) (computableGtPow Computable.id (computableGtC 8)))) (computableGtC 1))) (computableGtC 2)).of_eq fun k => rfl

end Arithmetic.E.PosMatrixSubData
