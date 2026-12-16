module
public import P.ArithmeticVariants.EtaleCoordinateSystems.NeIffExistsMaxImage
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition2
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition12
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition8
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition10
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition4
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition6
public import P.ArithmeticVariants.EtaleCoordinateSystems.StrictValuationCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition3
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition5
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition13

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

theorem liftCondition_207 : LiftCondition_25 ∧ LiftCondition_7 ∧ LiftCondition_67 ∧ LiftCondition_106 ∧ LiftCondition_75 ∧
    LiftCondition_123 ∧ LiftProCondition_2 ∧ LiftCondition_30 ∧ AbsoluteValueUpdateCondition ∧ LiftCondition_124 ∧ LiftCondition_90 :=
  ⟨liftCondition_24, liftCondition_14, liftCondition_37, liftCondition_40, liftCondition_39, liftCondition_56, strictValuationCondition,
    liftCondition_19, neIffExistsMaxImage, liftCondition_63, liftCondition_58⟩

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
