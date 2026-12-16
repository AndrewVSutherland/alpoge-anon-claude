import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticCondition
import P.EffectiveHeightBounds.ExplicitConeBounds.SubgroupMaxBound

namespace Arithmetic.AckermannBounds.PairFilterLogUpdateCommData

open Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : ValuationCondition H)
include h

theorem powBoundInProof_932 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_31 x ≤ H^[n + 5] b := by
  unfold arithmeticAbelianHeights_31
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1406 {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 13 G) (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_151 G x ≤ H^[n + 18] b := by
  unfold arithmeticAbelianHeights_151
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hG | apply h.add_memInProof
    | apply h.mulLeMax

theorem sizeLeTower_2 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_6 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_6
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1044 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_113 x ≤ H^[n + 7] b := by
  unfold arithmeticAbelianHeights_113
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_999 {G₁ : ℕ → ℕ} (hG₁ : ArithmeticCondition_131 H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : ArithmeticCondition_131 H b 10 G₂) {T : ℕ → ℕ}
    (hT : ArithmeticCondition_131 H b 21 T) (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_93 G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold arithmeticAbelianHeights_93
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply sizeLeTower_2 h | apply powBoundInProof_1044 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1118 (hx : x ≤ H^[n] b) :
    dependentInProof_7 x ≤ H^[n + 6] b := by
  unfold dependentInProof_7
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1040 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    dependentInProof_5 x y ≤ H^[n + 12] b := by
  unfold dependentInProof_5
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1118 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1084 {T : ℕ → ℕ} (hT : ArithmeticCondition_131 H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    dependentInProof_2 T x y ≤ H^[n + 39] b := by
  unfold dependentInProof_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hT
    | apply powBoundInProof_1040 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1503 {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 13 G) (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_201 G x ≤ H^[n + 34] b := by
  unfold arithmeticAbelianHeights_201
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hG | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_1941 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    dependentInProof_3 x y ≤ H^[n + 29] b := by
  unfold dependentInProof_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1118 h
    | apply powBoundInProof_1040 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1051 {T : ℕ → ℕ} (hT : ArithmeticCondition_131 H b 21 T) {C : ℕ → ℕ} (hC : ArithmeticCondition_131 H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    dependentInProof T C x y ≤ H^[n + 109] b := by
  unfold dependentInProof
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hT | apply hC
    | apply powBoundInProof_1941 h | apply powBoundInProof_1040 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1834 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_142 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_142
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1126 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_56 x ≤ H^[n + 19] b := by
  unfold arithmeticAbelianHeights_56
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1834 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1673 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_67 x y ≤ H^[n + 27] b := by
  unfold arithmeticAbelianHeights_67
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1126 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1632 {T : ℕ → ℕ → ℕ} (hT : ArithmeticCondition_173 H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : ArithmeticCondition_173 H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_138 T k₁ x ≤ H^[n + 180] b := by
  unfold arithmeticAbelianHeights_138
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hT | apply hk₁ | apply h.add_memInProof

theorem powBoundInProof_1294 {C₀ : ℕ → ℕ} (hC₀ : ArithmeticCondition_131 H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : ArithmeticCondition_173 H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : ArithmeticCondition_173 H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_109 C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold arithmeticAbelianHeights_109
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply powBoundInProof_1632 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1631 {T : ℕ → ℕ → ℕ} (hT : ArithmeticCondition_173 H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : ArithmeticCondition_173 H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : ArithmeticCondition_173 H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : ArithmeticCondition_131 H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : ArithmeticCondition_131 H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : ArithmeticCondition_173 H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_117 T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold arithmeticAbelianHeights_117
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply powBoundInProof_1632 h
    | apply powBoundInProof_1294 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1214 {B : ℕ → ℕ} (hB : ArithmeticCondition_131 H b 13 B) {T : ℕ → ℕ → ℕ} (hT : ArithmeticCondition_173 H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : ArithmeticCondition_173 H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : ArithmeticCondition_173 H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : ArithmeticCondition_131 H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : ArithmeticCondition_131 H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : ArithmeticCondition_173 H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_84 B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold arithmeticAbelianHeights_84
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply powBoundInProof_1631 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1873 {B : ℕ → ℕ} (hB : ArithmeticCondition_131 H b 10 B) {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    dependentInProof_9 B G x y ≤ H^[n + 868] b := by
  unfold dependentInProof_9
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hB
    | apply hG | apply powBoundInProof_1214 h | apply powBoundInProof_1084 h
    | apply powBoundInProof_1406 h | apply powBoundInProof_1051 h | apply powBoundInProof_1503 h
    | apply powBoundInProof_1126 h | apply powBoundInProof_1673 h

theorem subgroupLePow_3 {subgroupInProof_15 : ℕ → ℕ} (evalRingHomInProof_6 : ArithmeticCondition_131 H b 148 subgroupInProof_15) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : ArithmeticCondition_173 H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    subgroupInProof_53 subgroupInProof_15 J₀ x y ≤ H^[n + 1176] b := by
  unfold subgroupInProof_53
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply evalRingHomInProof_6 | apply hJ₀ | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem subgroupLePow {B : ℕ → ℕ} (hB : ArithmeticCondition_131 H b 7 B) {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : ArithmeticCondition_131 H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : ArithmeticCondition_131 H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    subgroupInProof_85 B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold subgroupInProof_85
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply subgroupLePow_3 h | apply powBoundInProof_999 h | apply powBoundInProof_1406 h
    | apply powBoundInProof_1873 h

theorem powBoundInProof_567 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_133 x y z ≤ H^[n + 140] b := by
  have step : ∀ c, arithmeticAbelianHeights_37 c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold arithmeticAbelianHeights_37
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
      | apply h.derivIdealSheafIterate_pow_le
  refine h.up (h.powBoundInProof_454 6 (i := n + 5) (n := 20) (x := fun j => arithmeticAbelianHeights_37^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.add_memInProof (h.up (h.add_memInProof (h.add_memInProof hx hy) (h.up hz (by omega))) (by omega))
      (xLePow_5 h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem powBoundInProof_1167 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hvImpl : v ≤ H^[n] b) :
    arithmeticAbelianHeights_40 x y z u v ≤ H^[n + 31] b := by
  unfold arithmeticAbelianHeights_40
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_903 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_51 x y ≤ H^[n + 36] b := by
  unfold arithmeticAbelianHeights_51
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1167 h
    | apply h.mulLeMax

end Arithmetic.AckermannBounds.PairFilterLogUpdateCommData
