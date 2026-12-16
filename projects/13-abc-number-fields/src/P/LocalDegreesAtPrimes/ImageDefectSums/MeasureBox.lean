import P.LocalDegreesAtPrimes.ImageDefectSums.BoxSums
import P.LocalDegreesAtPrimes.ImageDefectSums.StepNegNonneg
import P.LocalDegreesAtPrimes.ImageDefectSums.DerivationDerivationIdentity
import P.LocalDegreesAtPrimes.ImageDefectSums.PolynomialLog
import P.LocalDegreesAtPrimes.ImageDefectSums.LogPolynomial
import P.LocalDegreesAtPrimes.ImageDefectSums.UnfoldSumAddDistrib
import P.LocalDegreesAtPrimes.ImageDefectSums.SumRed
import P.LocalDegreesAtPrimes.ImageDefectSums.FinSumLeTsum
import P.LocalDegreesAtPrimes.ImageDefectSums.FloorNatCastBox
import P.LocalDegreesAtPrimes.ImageDefectSums.GoodStep
import P.LocalDegreesAtPrimes.ImageDefectSums.StepSupportMonomial
import P.LocalDegreesAtPrimes.ImageDefectSums.BoundSumLeSum
import P.LocalDegreesAtPrimes.ImageDefectSums.MeasureRes
import P.LocalDegreesAtPrimes.ImageDefectSums.SupBelow
import P.LocalDegreesAtPrimes.ImageDefectSums.PartsHU
import P.LocalDegreesAtPrimes.ImageDefectSums.SubBound2
import P.LocalDegreesAtPrimes.ImageDefectSums.HnPolynomialLog
import P.LocalDegreesAtPrimes.ImageDefectSums.SubCondition
import P.LocalDegreesAtPrimes.ImageDefectSums.FinSummable
import P.LocalDegreesAtPrimes.ImageDefectSums.SubmoduleHN
import P.LocalDegreesAtPrimes.ImageDefectSums.Arithmetic
import P.LocalDegreesAtPrimes.ImageDefectSums.HyLeRfl
import P.LocalDegreesAtPrimes.ImageDefectSums.GoodKey
import P.LocalDegreesAtPrimes.ImageDefectSums.ValuationConditionValuation
import P.LocalDegreesAtPrimes.ImageDefectSums.RelGrpOver
import P.LocalDegreesAtPrimes.ImageDefectSums.AssembleSupFinSummable
import P.LocalDegreesAtPrimes.ImageDefectBasics.InjInjective2
import P.LocalDegreesAtPrimes.ImageDefectBasics.IocIntegrableHsSub

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem measureInProof_4 : LogPrimesLogCondition :=
  Box.sumRed
    (Box.finSumLeTsum
      (ConvIndexTheory.hyLeRfl ConvIndexTheory.valuationConditionValuation (ConvIndexTheory.goodKey ConvIndexTheory.valuationConditionValuation) ConvIndexTheory.hyLeRfl_2)
      SummableNeTopOfTsumNeTopTheory.subCondition_2 (Box.hyHz ConvIndexTheory.hyLeRfl_2) (Box.goodStep ConvIndexTheory.valuationConditionValuation))
    (Box.primesCastNonneg
      (Box.boundSumLeSum (Box.stepSupportMonomial (Box.goodStep ConvIndexTheory.valuationConditionValuation))
        (Box.hyHz ConvIndexTheory.hyLeRfl_2)))

theorem measureBox : ModelConditionCondition_3 :=
  boxSums measureInProof_4 (partsHU ⟨SummableNeTopOfTsumNeTopTheory.subCondition_2, SummableNeTopOfTsumNeTopTheory.finSummable, Box.supBelow⟩) stepNegNonneg
    derivationDerivationIdentity polynomialLog hnPolynomialLog logPolynomial (ConvIndexTheory.boxInProof_18 measureInProof_4)
    SummableNeTopOfTsumNeTopTheory.finSummableHSClosed SummableNeTopOfTsumNeTopTheory.subBound_26 arithmeticInProof_122 ConvIndexTheory.submoduleHN StrictSubRelRelMapData.constantFamilyComparisonConstant_4 unfoldSumAddDistrib
    StrictSubRelRelMapData.assembleSupFinSummable SubBigOperatorsTheory.arithmeticAllDegreesForm_32 SubBigOperatorsTheory.finInProof_9 SubBigOperatorsTheory.injInjective_4 PadicValIntENNRealTheory.intFinDivFin
    PadicValIntENNRealTheory.iocIntegrableFinLab PadicValIntENNRealTheory.iocIntegrableHsSub

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
