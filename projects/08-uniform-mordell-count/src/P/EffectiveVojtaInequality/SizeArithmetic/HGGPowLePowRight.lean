module
public import P.EffectiveVojtaInequality.SizeArithmetic.ExpIdentityLeTrans
public import P.EffectiveVojtaInequality.SizeArithmetic.EraseFinsupp
public import P.EffectiveVojtaInequality.SizeArithmetic.OptionEquivLeftHPdef
public import P.EffectiveVojtaInequality.SizeArithmetic.CardMatrix
public import P.EffectiveVojtaInequality.SizeArithmetic.Matrix
public import P.EffectiveVojtaInequality.SizeArithmetic.InjectiveEqAlgebraMap

@[expose] public section

namespace Arithmetic.V.EffectiveForm.SizeCalculus

theorem hGGPowLePowRight : LiftCountCondition_6 :=
  expIdentityLeTrans hnoneInProof optionEquivLeftHPdef cardMatrix_3 polynomialMvPolynomial_47 mapZeroBoundedDegree

end Arithmetic.V.EffectiveForm.SizeCalculus
