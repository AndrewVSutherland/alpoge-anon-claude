import P.ArithmeticMiyaokaYau.SearchProcedure.UnivOfFinite
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial ParConstTheory

theorem boundedGraph : LamConditionCondition_7 := by
  intro T D
  have CharZeroGeneralTypeCondition := T.bounded
  exact {
    graph := ackBound_29 D
    eq := submoduleIdentity_70 D
    ne := fun h h' => D.not (submoduleIdentity_70 D h h')
    zero := constCastZeroGt CharZeroGeneralTypeCondition D
    one := constCastOneGt CharZeroGeneralTypeCondition D
    nat := castNatCastGt CharZeroGeneralTypeCondition D
    int := arithmeticEffectiveFormGt CharZeroGeneralTypeCondition D
    add := addGt_60 CharZeroGeneralTypeCondition D
    sub := subGt_30 CharZeroGeneralTypeCondition D
    neg := aevalGtInlGt CharZeroGeneralTypeCondition D
    mul := mulGt_25 CharZeroGeneralTypeCondition D
    inv := ackBoundSubmoduleIdentityGt CharZeroGeneralTypeCondition D
    div := mulGtDivEqMulInvGt CharZeroGeneralTypeCondition D
    pow := powGt_63 CharZeroGeneralTypeCondition D
    ite := ackBoundAndGt D
    sum := sumGt_35 CharZeroGeneralTypeCondition D
    prod := prodGt_44 CharZeroGeneralTypeCondition D
    det := detGt_4 CharZeroGeneralTypeCondition D
    aeval := aevalGt CharZeroGeneralTypeCondition D
    elim := elimGt_26
    indep := submoduleGtLinearIndependent CharZeroGeneralTypeCondition D }

end Arithmetic.EffectiveFormImpl
