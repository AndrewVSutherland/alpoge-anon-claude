module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableGt3
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.Corollaries
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NatDegreeDivLeOne
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MulNeZeroIffMax
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LogLogLeSelf
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.HHRpowNatCast
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.AbcStatementNaturalRadical2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.AbcStatementNaturalRadical
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCorollaries
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.InjectiveCastRingHom
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NeZeroPolynomial
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MaxRange
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LogIdentityLogNonneg
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.HcoefNatDegree
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.StrongInductionOn
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NatDegreeValuePos
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NatDegreeArithmetic
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ExistsMulAddMulEqCResultantNat
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MatrixDetLe
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.DerivativeNatDegree
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LeadingCoeffMulNeZero
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.PrimeFactorsCastNonneg
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticFunctionMoebius
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.OneLeIffNeZeroNeZero
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NatDegreeEval
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocCondition2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition6
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition7
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition4
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition2

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

variable {T : ℕ → ℕ → ℕ}

theorem arithmeticExplicitInequalities_32 (hT : ArithmeticCondition_44 T) : CastRingHomSeparableCondition_3 (arithmeticExplicitInequalities_4 T) :=
  abcStatementNaturalRadical_2 natDegreeDivLeOne mulNeZeroIffMax logLogLeSelf T hT

theorem arithmeticExplicitInequalities_39 (hT : ArithmeticCondition_44 T) : CastRingHomSeparableCondition_8 (arithmeticExplicitInequalities_5 T) :=
  abcStatementNaturalRadical natDegreeDivLeOne mulNeZeroIffMax hHRpowNatCast T hT

theorem posUnfoldIocCondition (hT : ArithmeticCondition_44 T) : PowerFreeCountPowerSaving (minDiscr_4 T) (arithmeticExplicitInequalities_12 T) :=
  natDegreeInProof_19 natDegreeArithmetic
    (natDegreeValuePos (neZeroPolynomial injectiveCastRingHom_3) (hcoefNatDegree maxRange_2 logIdentityLogNonneg)
      strongInductionOnInProof)
    (iocCondition_4 (iccIdentitySumSubDistrib natAbsNatAbsNeZero_2 cardPowersetCardLeCardOfInjOn) (iocSqrt dvdReflFind)
      (mulSumSumSubDistrib divAddModModLt) divAddModModLt
      (oneLeIffNeZeroNeZero_4 (leadingCoeffMulNeZero_2 unfoldCardProduct (derivativeNatDegree existsMulAddMulEqCResultantNat matrixDetLe)
        hleadLeadingCoeff posUnfold) primeFactorsCastNonneg)
      (natDegreeEval primeFactorsCastNonneg) (arithmeticFunctionMoebius_2 iocCondition_5) iocCondition_5) hT

theorem arithmeticExplicitInequalities_50 : CastRingHomSeparableCondition_33 := arithmeticCorollaries

theorem primeSquarefree_3 (hT : ArithmeticCondition_44 T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : LocallySquarefreeOnUnits f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact primeSquarefree_2 hsep hr hl hA

theorem computableGt_104 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_4 T x.1 x.2.1 x.2.2) ∧ Computable₂ (arithmeticExplicitInequalities_5 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => minDiscr_4 T x.1 x.2.1 x.2.2) ∧ Computable (arithmeticExplicitInequalities_12 T) :=
  computableGt_72 (computableCondition_33 computableCondition_70 computableCondition_35)
    computableCondition_75 hT

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
