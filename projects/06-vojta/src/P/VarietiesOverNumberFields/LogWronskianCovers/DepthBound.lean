import P.ArithmeticVariants.ExplicitTowerBounds.SchemeSetting
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange3
import P.VojtaSharpForm.GermDepthBounds.DimLogTower

namespace Arithmetic.ErrSizeTheory
open Arithmetic.V Arithmetic.TowerFactorials

theorem dualRegFilter : TowerLogCondition_2 := by
  have h := dualReg filterInProof_2 _ _ towerGt_4
  beta_reduce at h
  have closed := (errInProof_4 (dimTower compactnessRegSpecialise.arithmeticInProof)).2
  unfold towerFactorial_2 at closed
  exact closed h

theorem filterInProof_47 : NumberFieldIdealSheafDataCondition_8 := (atlasValueIdentity filterInProof_2).2.2 dualRegFilter

theorem depthBound_7 (g j : ℕ) : SharpForm.expFactorialFactorial g j ≤ SharpForm.threeFold g j :=
  dimLogTower compactnessRegSpecialise.arithmeticInProof g j

end Arithmetic.ErrSizeTheory
