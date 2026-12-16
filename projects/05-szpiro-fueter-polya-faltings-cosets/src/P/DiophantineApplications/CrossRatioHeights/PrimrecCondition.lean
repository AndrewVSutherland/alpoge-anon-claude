module
public import P.DiophantineApplications.CrossRatioHeights.PrimrecRangeCondition

@[expose] public section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

namespace PrimrecCondition_3

theorem primrecGtMul_4 : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem primrecGtAdd_6 :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) primrecGtMul_4)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp primrecGtMul_4 primrecGtMul_4) primrecGtMul_4) Primrec.id))
    primrecGtMul_4

end PrimrecCondition_3

open PrimrecCondition_3 in
theorem primrecCondition : PrimrecCondition_3 :=
  Primrec.of_eq primrecGtAdd_6 fun d => by unfold arithmeticExplicitInequalities_9; ring

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
