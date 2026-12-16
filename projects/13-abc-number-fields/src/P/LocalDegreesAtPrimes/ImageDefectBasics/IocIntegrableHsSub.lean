import P.LocalDegreesAtPrimes.ImageDefectBasics.IocIntegrable
import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesRelCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.DivFin
import P.LocalDegreesAtPrimes.ImageDefectBasics.KposSupportMonomial
import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesForm
import P.LocalDegreesAtPrimes.ImageDefectBasics.FinTransEq
import P.LocalDegreesAtPrimes.ImageDefectBasics.IntFin
import P.LocalDegreesAtPrimes.ImageDefectBasics.MapNatCastMapIntCast
import P.LocalDegreesAtPrimes.ImageDefectBasics.InjInjective2

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

theorem iocIntegrable_2 : PrimesLogCondition_4 :=
  imageSubsetLhs (partToReal (arithmeticAllDegreesForm_41 SubBigOperatorsTheory.subIdentityGrpOver) matrixSubmoduleSystem) SubBigOperatorsTheory.arithmeticAllDegreesForm_27
      iocIntegrable

theorem intFinDivFin : LogCondition_7 :=
  mapNatCastMapIntCast (intFin (divFin (arithmeticAllDegreesForm_42 SubBigOperatorsTheory.subIdentityGrpOver) finTransEq)
    (arithmeticAllDegreesForm_35 SubBigOperatorsTheory.subIdentityGrpOver) iocIntegrable) SubBigOperatorsTheory.arithmeticAllDegreesForm_27

theorem iocIntegrableFinLab : PrimesLogCondition_5 := kposSupportMonomial iocIntegrable_2 (finLab finDet)

theorem iocIntegrableHsSub : PrimesStepCondition := toRealZero iocIntegrable_2 (hsSub matrixDet_13)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
