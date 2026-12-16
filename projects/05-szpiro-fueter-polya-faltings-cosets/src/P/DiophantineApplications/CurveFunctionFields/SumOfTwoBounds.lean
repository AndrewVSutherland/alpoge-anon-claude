import P.DiophantineApplications.CurveFunctionFields.BinaryPolynomial
import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition5
import P.DiophantineApplications.CurveFunctionFields.SchemeSetting
import P.EffectiveVojtaInequality.UltrafilterFrames.SimpleMatrix
import P.EffectiveVojtaInequality.UltrafilterFrames.StrictValuation
import P.EffectiveVojtaInequality.UltrafilterFrames.ValuationMapMul
import P.EffectiveVojtaInequality.UltrafilterFrames.DerivationEqn
import P.DiophantineApplications.CurveFunctionFields.ArithmeticDeduction
import P.EffectiveHeightBounds.FormHeights.UnfoldLeSelfPow
import P.DiophantineApplications.CurveDerivativeSizes.IsAlgebraicZeroHcomapEq
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves
import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap
import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
import P.EffectiveHeightBounds.KappaConstants.Kappa41

namespace Arithmetic.Deduction.RationalValues

theorem arithmeticInProof_261 : CharZeroAlgebraicIndependent_7 :=
  coneFunctionField _ (Arithmetic.arithmeticInProof_376.arithmeticSchemeSetting_18.2 Arithmetic.arithmeticInProof_376.arithmeticSchemeSetting_18.1).2.2

theorem arithmeticSimpleMatrix : CharZeroIsAlgClosedCondition_38 :=
  arithmeticCondition_108 (Arithmetic.V.SpaceAnalyticAtCondition.simpleMatrix Arithmetic.V.SpaceAnalyticAtCondition.strictValuation Arithmetic.V.SpaceAnalyticAtCondition.valuationMapMul
    Arithmetic.V.SpaceAnalyticAtCondition.derivationEqn)

theorem degreeLeGenus : CastPosDefCondition :=
  hconstSubsingleton arithmeticSimpleMatrix
    (Corollaries.Curves.isAlgebraicZeroHcomapEq Corollaries.Curves.corollariesCurves
      Corollaries.Curves.hspanLinearMap)
    Corollaries.Curves.hspanLinearMap (Corollaries.Curves.linearMapToSpanSingleton Corollaries.Curves.hspanLinearMap)

open Arithmetic.Roth.Subspace in
def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

theorem sumOfTwoBoundsEqAdd (A : ℕ → ℕ → ℕ → ℕ) : sumOfTwoBounds A = A 2 1 0 + A 3 1 0 := rfl

def termsConst : ℕ := sumOfTwoBounds subspaceConstant

theorem algebraMapIff : UnivGcdCondition termsConst :=
  Eq.mpr (congrArg UnivGcdCondition (sumOfTwoBoundsEqAdd subspaceConstant)) (unfoldLeSelfPow subspaceConstant Arithmetic.Roth.Subspace.computableCondition_74)

end Arithmetic.Deduction.RationalValues
