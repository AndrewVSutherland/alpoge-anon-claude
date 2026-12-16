import P.FixedDegreeWittMethod.WittVectorFiltrations.MulIdentityHaMap
import P.FixedDegreeWittMethod.WittVectorFiltrations.HspanHcard
import P.FixedDegreeWittMethod.WittVectorFiltrations.HchartCoeff
import P.FixedDegreeWittMethod.WittVectorFiltrations.MatrixDependentCoeffMap
import P.FixedDegreeWittMethod.WittVectorFiltrations.SubMembershipInr
import P.FixedDegreeWittMethod.WittVectorFiltrations.MapAlgHomElimInr
import P.FixedDegreeWittMethod.WittVectorFiltrations.HmonoSubmodule
import P.FixedDegreeWittMethod.WittVectorFiltrations.HmonoHa
import P.FixedDegreeWittMethod.WittVectorFiltrations.MulIdentityPowPos
import P.FixedDegreeWittMethod.WittVectorFiltrations.LeTransLeSelfPow
import P.FixedDegreeWittMethod.WittVectorFiltrations.WittVectorTruncate
import P.FixedDegreeWittMethod.WittVectorFiltrations.IndexBound2
import P.FixedDegreeWittMethod.WittVectorFiltrations.HunitBotIdentity

namespace Arithmetic.FixedDegree

theorem spanInverse : ArithmeticFixedDegreeCondition_10 := fun span sub _ inverse =>
  mulIdentityHaMap (hspanHcard span inverse) (hchartCoeff span sub)
    (matrixDependentCoeffMap subMembershipInr mapAlgHomElimInr hmonoSubmodule
      hmonoHa span sub)
    (mulIdentityPowPos span (leTransLeSelfPow_2 span sub) (wittVectorEval_4 span sub)
      (indexBound_2 span sub))
    hunitBotIdentity

end Arithmetic.FixedDegree
