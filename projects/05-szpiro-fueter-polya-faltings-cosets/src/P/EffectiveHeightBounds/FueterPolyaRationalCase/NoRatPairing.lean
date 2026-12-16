module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.SupportTotalDegree
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ExistsLift
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ExistsIdealMvPolynomial
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Shift
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ClosedCondition
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ShortPrimes
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.MvPolynomial
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.IntermediateField
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.EvalEqZero
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.TranscendentalIsFractionRing
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.AlgebraicClosureRatFunc
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.RootIff
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.PushNot
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.SubCarrier
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ElimAlgebraMap
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.AevalIdentity
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Specialise
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Derivation2
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.AlgebraicClosureIndependent
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.HoverSubmodule
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Derivative
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Subalgebra
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.RatFunc
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Subalgebra2
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Derivation
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.RangeNatDegree
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.HsHcard
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ResidueNeEval
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Subst
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.ExpIdentity

@[expose] public section

namespace Arithmetic.Deduction.RationalValues

theorem filterInProof_2 : BirationalData where
  mvPolynomialDvdAeval := mvPolynomialDvdAeval
  wittVectorCoeff := wittVectorCoeff
  logPos := logPos
  reduceShiftInProof := reduceShiftInProof
  closedCondition_13 := closedCondition_13
  shortPrimes := shortPrimes
  addZeroUnfold := addZeroUnfold
  derivationSubalgebraOpens := derivationSubalgebraOpens
  matrixDet_15 := matrixDet_15
  transcendentalIsFractionRing := transcendentalIsFractionRing
  algebraicClosureRatFunc := algebraicClosureRatFunc
  taylor := aevalIdentity_10
  pushNotInProof_14 := pushNotInProof_14
  hcomapEqNatDegree := hcomapEqNatDegree
  polynomialFiniteSetOfPredIsRoot := polynomialFiniteSetOfPredIsRoot
  simple := aevalIdentity_17
  specialiseImpl := specialiseImpl
  hcomapEqHSpec := hcomapEqHSpec
  lift := lift
  hoverSubmodule := hoverSubmodule
  frameInProof_18 := frameInProof_18
  indicatorIdentity_7 := indicatorIdentity_7
  ratFunc_52 := ratFunc_52
  arithmeticDeduction_4 := arithmeticDeduction_4
  cover := valuationIdentity_6
  independent := algebraicIndependentGtAlgebraMap
  hsHcard := hsHcard
  residueNeEval := residueNeEval
  hcInProof := hcInProof
  aevalAevalDerivative := aevalAevalDerivative

theorem noRatPairing : CharZeroAlgebraicIndependent_7 → CharZeroIsAlgClosedCondition_38 → CastPosDefCondition → NoRatPairing :=
  filterInProof_2.top

end Arithmetic.Deduction.RationalValues
