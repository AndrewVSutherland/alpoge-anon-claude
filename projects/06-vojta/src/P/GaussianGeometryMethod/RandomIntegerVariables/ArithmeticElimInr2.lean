import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticSubmoduleCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIsProbabilityMeasure
import P.GaussianGeometryMethod.RandomIntegerVariables.LocProductSubmodules
import P.GaussianGeometryMethod.RandomIntegerVariables.HELoc
import P.GaussianGeometryMethod.RandomIntegerVariables.DerivationDetLaw
import P.GaussianGeometryMethod.RandomIntegerVariables.BoxMeasureIdentity
import P.GaussianGeometryMethod.RandomIntegerVariables.ZModDependsOn
import P.GaussianGeometryMethod.RandomIntegerVariables.ZModAddMonoidHom
import P.GaussianGeometryMethod.RandomIntegerVariables.AnalyticAtLoc
import P.GaussianGeometryMethod.RandomIntegerVariables.Submodule
import P.GaussianGeometryMethod.RandomIntegerVariables.UnfoldHQ
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr

namespace Arithmetic.E

theorem arithmeticElimInr : SubmoduleConditionZSubmodule :=
  arithmeticSubmoduleCondition Arithmetic.E.elimInr.unfoldMeasure
    Arithmetic.E.elimInr.unfoldMeasure_2
    Arithmetic.E.elimInr.locSubmodule
    Arithmetic.E.elimInr.locProductSubmodules
    Arithmetic.E.elimInr.unfoldLeTrans
    Arithmetic.E.elimInr.keyMeasure
    Arithmetic.E.elimInr.inlInrAbsNonneg
    Arithmetic.E.elimInr.boxMeasureIdentity
    Arithmetic.E.elimInr.derivationDetLaw
    Arithmetic.E.elimInr.submoduleReal
    Arithmetic.E.elimInr.hZDependsOn
    Arithmetic.E.elimInr.hZLoc_2
    Arithmetic.E.elimInr.analyticAtLoc_2
    Arithmetic.E.elimInr.unfoldHQ
    Arithmetic.E.elimInr.arithmeticElimInr_3
    Arithmetic.E.elimInr.zModDependsOn
    Arithmetic.E.elimInr.zModAddBound
    Arithmetic.E.elimInr.locZMod_2
    Arithmetic.E.elimInr.zModCongrF
    Arithmetic.E.elimInr.polynomialZMod_2
    Arithmetic.E.elimInr.hbExistsRightInv_2
    Arithmetic.E.elimInr.hELoc
    Arithmetic.E.elimInr.unfoldLeTrans_2
    Arithmetic.E.elimInr.zUnfold
    Arithmetic.E.elimInr.arithmeticElimInr_2
    Arithmetic.E.elimInr.zModAddMonoidHom_3
    Arithmetic.E.elimInr.hZLoc

end Arithmetic.E
