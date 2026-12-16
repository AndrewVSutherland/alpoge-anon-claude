import P.MilnorWoodMethod.NormalCrossingCharts.ContainsSpecialLinear

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic

def LogCondition_33 : Prop := Log.CharZeroModelCondition → CharZeroModelCondition_27
def ArithmeticConditionCondition_83 : Prop := SubalgebraFormallySmoothCondition → SubalgebraPrimeSpectrumCondition_2
def ArithmeticCondition_15 : Prop := CharZeroHasTrdegCondition → EtaleCoordinatesDerivationCondition → CharZeroModelCondition_27 → SubalgebraFormallySmoothCondition → SubalgebraPrimeSpectrumCondition_2 → ModelSubalgebraCondition → NumberFieldEqnConditionCondition
def ArithmeticCondition_37 : Prop := EtaleCoordinatesDerivationCondition → SubalgebraFormallySmoothCondition → CharZeroSubalgebraCondition_3 → MaxCandidateOrderCondition
def LiftPairCondition : Prop := EtaleCoordinatesDerivationCondition → DependentEqnMvPolynomialDependent
def SubalgebraConditionCondition_15 : Prop := PolynomialMvPolynomialCondition → SpacePtsCondition_3 → SubalgebraUnivCondition
def SubalgebraConditionCondition_5 : Prop := SpacePtsCondition_3 → SubalgebraUnivCondition → DerivationFderivConditionCondition
def SubalgebraConditionCondition_7 : Prop := MvPolynomialPolynomialCondition_2 → SpacePtsCondition_3 → SubalgebraCondition_14
def SubalgebraConditionCondition_18 : Prop := PtsDetIdentityCondition → MvPolynomialPolynomialCondition_3 → SpacePtsCondition_3 → TopFormModelValuationSubring
def SubalgebraConditionCondition_3 : Prop := ModelCondition → SubmonoidCondition_3 → SpacePtsCondition_3 → SubalgebraUnivCondition → DerivationFderivConditionCondition → SubalgebraCondition_14 → TopFormModelValuationSubring →
  DerivationModelCondition
def ContainsSpecialLinearMatrixCondition_7 : Prop := DependentEqnMvPolynomialDependent → SubalgebraAdjoinCondition → SubalgebraIsFractionRingCondition_8
def LiftConditionCondition_2 : Prop := ModelCondition → TopologicalSpaceCoeffCondition → PolynomialMvPolynomialNumRelData
def ContainsSpecialLinearMatrixCondition_9 : Prop := SpaceMvPolynomialCondition_3 → TopologicalSpaceCoeffCondition → SubalgebraAdjoinCondition → SubalgebraIsFractionRingCondition_8 → TopologicalSpaceSpaceCondition_5 → SubalgebraIsFractionRingCondition_7 →
  PolynomialMvPolynomialNumRelData → ElimConditionCondition
def ContainsSpecialLinearMatrixCondition_8 : Prop := ModelCondition → ContinuousOnCondition_3 → ElimConditionCondition → InlIdentityElimConditionCondition → ModelSubmoduleCondition_3
def ContainsSpecialLinearMatrixCondition_3 : Prop := EtaleCoordinatesDerivationCondition → NumberFieldEqnConditionCondition → MaxCandidateOrderCondition → ContainsSpecialLinearImpl → MatrixCondition_2 → DerivationModelCondition → PolynomialMvPolynomialNumRelData → ElimConditionCondition →
  InlIdentityElimConditionCondition → ModelSubmoduleCondition_3 → CombCondition → PositivityImpl → MvPolynomialHomogeneousIsData

structure AlgebraicImpl : Prop where
  logInProof_20 : Log.CharZeroModelCondition
  spanBound_3 : CharZeroHasTrdegCondition
  cover : SubmonoidCondition_3
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  bounded : MvPolynomialPolynomialCondition_2
  rankLePow : PtsDetIdentityCondition
  toSubringLocalRing : MvPolynomialPolynomialCondition_3

theorem coverPoints (h : AlgebraicImpl) (aevalEqPolynomial : EtaleCoordinatesDerivationCondition) (model : LogCondition_33) (away : SubalgebraFormallySmoothCondition)
    (cardBound : ArithmeticConditionCondition_83) (cocyclesInProof_3 : ModelSubalgebraCondition) (atlas : ArithmeticCondition_15) (two : CharZeroSubalgebraCondition_3) (glue : ArithmeticCondition_37)
    (presentation : LiftPairCondition) (factorialBound : ContainsSpecialLinearImpl) (frame : MatrixCondition_2) (points : SpacePtsCondition_3) (cover : SubalgebraConditionCondition_15)
    (fderivCondition : SubalgebraConditionCondition_5) (normLeEval : SubalgebraConditionCondition_7) (descendsImpl : SubalgebraConditionCondition_18) (cardBoundBGt : SubalgebraConditionCondition_3)
    (space : SubalgebraAdjoinCondition) (inverse : ContainsSpecialLinearMatrixCondition_7) (finite : TopologicalSpaceSpaceCondition_5) (extend : SubalgebraIsFractionRingCondition_7)
    (projection : LiftConditionCondition_2) (baseIdealMembership : ContainsSpecialLinearMatrixCondition_9) (cocyclesInProof_2 : InlIdentityElimConditionCondition) (form : ContainsSpecialLinearMatrixCondition_8)
    (formsImpl : ContainsSpecialLinearMatrixCondition_3) (connected : SpaceMvPolynomialCondition_3) (common : TopologicalSpaceCoeffCondition) (comb : ContinuousOnCondition_3)
    (canonical : CombCondition) (bGt : ModelCondition) (positive : PositivityImpl) : MvPolynomialHomogeneousIsData :=
  have hc := cover h.openPartialHomeomorphEqTarget points
  have hp := projection bGt common
  have hd := baseIdealMembership connected common space (inverse (presentation aevalEqPolynomial) space) finite extend hp
  formsImpl aevalEqPolynomial (atlas h.spanBound_3 aevalEqPolynomial (model h.logInProof_20) away (cardBound away) cocyclesInProof_3) (glue aevalEqPolynomial away two) factorialBound frame
    (cardBoundBGt bGt h.cover points hc (fderivCondition points hc) (normLeEval h.bounded points)
      (descendsImpl h.rankLePow h.toSubringLocalRing points)) hp hd cocyclesInProof_2 (form bGt comb hd cocyclesInProof_2) canonical positive

end Arithmetic.MilnorWood.CoversAndRothBounds
