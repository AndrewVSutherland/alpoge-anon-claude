module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition

@[expose] public section

namespace Corollaries.Curves
open Arithmetic.V.EffectiveForm

theorem valuationConditionIterate : LiftConditionCondition_22 := by
  intro hRootInProof_4 hWr iterateMul factorialInProof_190 reflInProof_17 iterateMul_3 iterateMul_2 iffInProof_3 frameInProof_98 hVal spanInProof_20 G G' liftInProof_39 hunitInProof_4
  have hG : ValuationCondition G := liftInProof_39.1
  have hG3 : ValuationCondition G^[3] := (frameInProof_98 G hG).2.1 2
  have hMod := iterateMul_3 frameInProof_98 (iterateMul hRootInProof_4 hWr) factorialInProof_190 G^[3] hG3 (reflInProof_17 frameInProof_98 G hG)
  rw [← Function.iterate_mul] at hMod
  exact iffInProof_3 frameInProof_98 hVal spanInProof_20 G G' liftInProof_39 hunitInProof_4 hMod (iterateMul_2 frameInProof_98 hVal G hG)

end Corollaries.Curves
