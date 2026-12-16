module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition3

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

def HspanFinrankMatrixCondition : Prop :=
  ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → DerivationValuationCondition → CardNatAbsCondition_2 → PowerSeriesMatrixCondition →
  NormedAddCommGroupInnerProduct_3 hspanFinrank → NumberFieldFinrankCondition_20 → CharZeroPointCondition_4 → CharZeroPointCondition_3 → CharZeroBirationalCondition → NumberFieldIsIntegralCondition → CharZeroTranscendentalCondition →
  CharZeroLinearIndependentCondition → CharZeroTranscendentalCondition_2 → CharZeroDerivationCondition_4 → DerivationRangeCondition → CharZeroAdjoinCondition → CharZeroCardCarrierCondition_4 → MatrixInProof_4 →
  CharZeroCardCarrierCondition_3 → CharZeroCardCarrierCondition_2 → CardCarrierPowerSeriesCondition → DerivationLinearIndependentCondition → CharZeroCardCarrierCondition → SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13 →
  LiftCondition_65 → CorollariesCurvesCondition_2 → LiftCondition_63 → CorollariesCurvesCondition → LiftCondition_91 → LiftLiftConditionCondition_3 →
  LiftLiftConditionCondition_4 → LiftConditionLiftCondition_2 → LiftCondition_8 → LiftCondition_37 → LiftCondition_62 → LiftCondition_87 →
  LiftMatrixCondition_2 → LiftMatrixCondition → LiftCondition_76 → LiftCondition_88 → MatrixLiftCondition_5 → LiftCondition_85 →
  LiftCondition_40 → LiftCondition_73 → LiftCondition_41 → LiftCondition_86 → LiftCondition_97 → LiftCondition_69 →
  LiftCondition_79 → CorollariesIntegralCondition

end Corollaries.Curves
