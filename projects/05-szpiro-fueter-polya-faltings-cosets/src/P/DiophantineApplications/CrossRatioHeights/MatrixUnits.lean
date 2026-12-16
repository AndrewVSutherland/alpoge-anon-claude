module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

theorem matrixUnits : ArithmeticCondition_318 := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end Arithmetic.PreperiodicPoints
