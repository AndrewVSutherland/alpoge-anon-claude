import P.VarietiesOverNumberFields.LogWronskianCovers.DepthBound
import P.VarietiesOverNumberFields.LogWronskianCovers.LogLeAddOfNonnegRight
import P.VarietiesOverNumberFields.LogWronskianCovers.AdjoinRange
import P.ArithmeticVariants.ExplicitTowerBounds.ValueHNSupportIdentity

namespace Arithmetic.TowerBounds
open Arithmetic.V Arithmetic.TowerFactorials

theorem towerCondition_7 : TowerLogCondition_4 := towerCondition_4.2 arithmeticInProof_250

theorem langUnfold : TowerLogCondition_5 := by
  have lang := arithmeticInProof_208
  unfold TowerLogCondition at lang
  have h := powGtErr lang
  beta_reduce at h
  exact h

theorem logCondition_24 : LogCondition_31 :=
  errInProof_8 ErrSizeTheory.depthBound_7 SharpForm.logCondition_15

theorem logCondition_20 : LogCondition_36 := errImp compactnessRegSpecialise.maximalIdealEqLog _ _ logCondition_24

end Arithmetic.TowerBounds
