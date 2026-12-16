module
public import P.DiophantineApplications.CurveFunctionFields.MvPolynomialFractionRing
public import P.DiophantineApplications.CurveFunctionFields.Arithmetic
public import P.DiophantineApplications.CurveFunctionFields.IsScalarTower
public import P.DiophantineApplications.CurveFunctionFields.Derivation

@[expose] public section

namespace Corollaries.Curves

theorem corollariesCurves_8 : Corollaries.Curves.CharZeroAdjoinCondition :=
  Arithmetic.CurveFunctionFields.isDomainFractionRing Arithmetic.CurveFunctionFields.arithmeticInProof_98 Arithmetic.CurveFunctionFields.isScalarTowerTranscendental
    Arithmetic.CurveFunctionFields.derivationInProof_44

end Corollaries.Curves
