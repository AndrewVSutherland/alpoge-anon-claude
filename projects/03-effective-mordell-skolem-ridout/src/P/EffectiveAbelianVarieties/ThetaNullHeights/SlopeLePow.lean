import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticCondition
import P.ThetaNullHeights.SizedThetaPresentations.ENNReal
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial3

namespace Arithmetic.AckermannBounds.PairFilterLogUpdateCommData

open Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SpecialLinearGroupData Arithmetic.AbelianHeights.SizedThetaPresentations ExplicitAbelianVarieties

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : ValuationCondition H)
include h

theorem powBoundInProof_550 (hx : x ≤ H^[n] b) :
    QExpansionSystems.systemInProof x ≤ H^[n + 12] b := by
  unfold QExpansionSystems.systemInProof
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_836 (hx : x ≤ H^[n] b) :
    QExpansionSystems.systemInProof_5 x ≤ H^[n + 18] b := by
  unfold QExpansionSystems.systemInProof_5
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_550 h
    | apply h.add_memInProof | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_615 (hx : x ≤ H^[n] b) :
    QExpansionSystems.systemInProof_3 x ≤ H^[n + 74] b := by
  unfold QExpansionSystems.systemInProof_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_550 h
    | apply powBoundInProof_836 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_449 (hx : x ≤ H^[n] b) :
    QExpansionSystems.systemInProof_2 x ≤ H^[n + 97] b := by
  unfold QExpansionSystems.systemInProof_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply powBoundInProof_836 h | apply powBoundInProof_615 h | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_775 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    QExpansionSystems.domainInProof x y z u ≤ H^[n + 12] b := by
  unfold QExpansionSystems.domainInProof
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1882 (hx : x ≤ H^[n] b) :
    matrixInProof_226 x ≤ H^[n + 6] b := by
  unfold matrixInProof_226
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply addBound_22

theorem powBoundInProof_1009 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    infinitePlaceInProof_3 x y ≤ H^[n + 86] b := by
  unfold infinitePlaceInProof_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1882 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_379 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_2 x ≤ H^[n + 9] b := by
  unfold arithmeticAbelianHeights_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply addBound_22

theorem powBoundInProof_406 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    infinitePlaceInProof_8 x y z ≤ H^[n + 210] b := by
  unfold infinitePlaceInProof_8
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_449 h
    | apply powBoundInProof_775 h | apply powBoundInProof_1009 h | apply powBoundInProof_379 h | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem factorialLePow_10 (hx : x ≤ H^[n] b) :
    factorialInProof x ≤ H^[n + 8] b := by
  unfold factorialInProof
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_1042 (hx : x ≤ H^[n] b) :
    factorialMatrix_2 x ≤ H^[n + 44] b := by
  unfold factorialMatrix_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply factorialLePow_10 h
    | apply powBoundInProof_1882 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_478 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    factorialMatrixMatrix x y ≤ H^[n + 63] b := by
  unfold factorialMatrixMatrix
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1042 h
    | apply powBoundInProof_1882 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_1148 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_41 x ≤ H^[n + 5] b := by
  unfold arithmeticAbelianHeights_41
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply addBound_22

theorem powBoundInProof_1401 (hx : x ≤ H^[n] b) :
    factorialInProof_41 x ≤ H^[n + 26] b := by
  unfold factorialInProof_41
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1148 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_1501 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    factorialInProof_51 x y ≤ H^[n + 43] b := by
  unfold factorialInProof_51
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1401 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_984 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_20 x ≤ H^[n + 16] b := by
  unfold arithmeticAbelianHeights_20
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1440 (hx : x ≤ H^[n] b) :
    dualInProof_12 x ≤ H^[n + 63] b := by
  unfold dualInProof_12
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1501 h
    | apply powBoundInProof_984 h | apply h.mulLeMax

theorem powBoundInProof_1899 (hx : x ≤ H^[n] b) :
    dualInProof_53 x ≤ H^[n + 68] b := by
  unfold dualInProof_53
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1440 h | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_399 (hx : x ≤ H^[n] b) :
    dualInProof_17 x ≤ H^[n + 202] b := by
  unfold dualInProof_17
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1899 h
    | apply powBoundInProof_1440 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_371 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_13 x y ≤ H^[n + 49] b := by
  unfold arithmeticAbelianHeights_13
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_984 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1439 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    factorialInProof_90 x y ≤ H^[n + 16] b := by
  unfold factorialInProof_90
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le
    | apply h.factorialLeExp

theorem powBoundInProof_1760 (hx : x ≤ H^[n] b) :
    evalSubmoduleSubfield x ≤ H^[n + 5] b := by
  unfold evalSubmoduleSubfield
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply addBound_22

theorem powBoundInProof_1237 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hvImpl : v ≤ H^[n] b) :
    factorialInProof_80 x y z u v ≤ H^[n + 33] b := by
  unfold factorialInProof_80
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1439 h | apply powBoundInProof_1760 h
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1093 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hvImpl : v ≤ H^[n] b) :
    factorialInProof_65 x y z u v ≤ H^[n + 38] b := by
  unfold factorialInProof_65
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1237 h | apply h.mulLeMax
    | apply coordLeWithZero

theorem powBoundInProof_1741 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hvImpl : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    factorialInProof_89 x y z u v w p ≤ H^[n + 152] b := by
  unfold factorialInProof_89
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h
    | apply powBoundInProof_1093 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1357 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hvImpl : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    ackGt_3 x y z u v w p ≤ H^[n + 226] b := by
  unfold ackGt_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1237 h
    | apply powBoundInProof_1741 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply coordLeWithZero

theorem powBoundInProof_1365 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hvImpl : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    arithmeticAllDegreesForm_5 x y z u v w p ≤ H^[n + 326] b := by
  unfold arithmeticAllDegreesForm_5
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1093 h
    | apply powBoundInProof_1760 h | apply powBoundInProof_1357 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1748 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_23 x ≤ H^[n + 12] b := by
  unfold arithmeticAbelianHeights_23
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_1150 (hx : x ≤ H^[n] b) :
    factorialInProof_67 x ≤ H^[n + 41] b := by
  unfold factorialInProof_67
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h | apply powBoundInProof_1748 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_1957 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_25 x ≤ H^[n + 31] b := by
  unfold arithmeticAbelianHeights_25
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h | apply powBoundInProof_1748 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1612 (hx : x ≤ H^[n] b) :
    factorialInProof_69 x ≤ H^[n + 16] b := by
  unfold factorialInProof_69
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem powBoundInProof_1223 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_27 x ≤ H^[n + 12] b := by
  unfold arithmeticAbelianHeights_27
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1760 h | apply h.add_memInProof
    | apply h.mulLeMax

theorem slopeLePow_2 {slope : ℕ → ℕ → ℕ} (equationInProof : ArithmeticCondition_173 H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticExplicitInequalities_2 slope x y ≤ H^[n + 1656] b := by
  unfold arithmeticExplicitInequalities_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply equationInProof | apply powBoundInProof_1365 h
    | apply powBoundInProof_1748 h | apply powBoundInProof_1150 h | apply powBoundInProof_1957 h | apply powBoundInProof_1760 h | apply powBoundInProof_1612 h
    | apply powBoundInProof_1223 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply max_le

theorem slopeLePow {slope : ℕ → ℕ → ℕ} (equationInProof : ArithmeticCondition_173 H b 52 slope) (hx : x ≤ H^[n] b) :
    rangeSlope slope x ≤ H^[n + 4992] b := by
  unfold rangeSlope
  refine infinitePlaceLeLogHeight h 3322 ?_ fun _ _ => infinitePlaceLeLogHeight h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply equationInProof
    | apply slopeLePow_2 h | apply h.add_memInProof

end Arithmetic.AckermannBounds.PairFilterLogUpdateCommData
