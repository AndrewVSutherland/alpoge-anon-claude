import P.EffectiveLogDerivatives.AckermannBounds.PowBound2

namespace Arithmetic.AckermannBounds.PairFilterLogUpdateCommData

open Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : ValuationCondition H)
include h

theorem powBoundInProof_1751 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_71 x ≤ H^[n + 16] b := by
  unfold arithmeticAbelianHeights_71
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1642 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_98 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_98
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1478 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_64 x ≤ H^[n + 11] b := by
  unfold arithmeticAbelianHeights_64
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1642 h
    | apply h.add_memInProof

theorem powBoundInProof_1383 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_72 x ≤ H^[n + 8] b := by
  unfold arithmeticAbelianHeights_72
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_954 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_76 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_76
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1029 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_50 x ≤ H^[n + 9] b := by
  unfold arithmeticAbelianHeights_50
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1961 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_62 x ≤ H^[n + 8] b := by
  unfold arithmeticAbelianHeights_62
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1554 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_58 x ≤ H^[n + 14] b := by
  unfold arithmeticAbelianHeights_58
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1961 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1412 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_26 x ≤ H^[n + 25] b := by
  unfold arithmeticAbelianHeights_26
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1554 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1770 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hvImpl : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    LtAddOneIffLogHeightSwapTheory.computableInProof_55 x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold LtAddOneIffLogHeightSwapTheory.computableInProof_55
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem sqrtLeExp {FP : ℕ → ℕ} (hFPImpl : ArithmeticCondition_131 H b 14 FP) {MvPolynomialSubringCondition_2 : ℕ → ℕ} (distCone : ArithmeticCondition_131 H b 11 MvPolynomialSubringCondition_2) {IdealMvPolynomialCondition : ℕ → ℕ}
    (logHeightInProof_10 : ArithmeticCondition_131 H b 9 IdealMvPolynomialCondition) {submoduleFrame : ℕ → ℕ} (hSubmoduleLeM : ArithmeticCondition_131 H b 12 submoduleFrame) {RelAevalAllRelData : ℕ → ℕ} (hcomapEq : ArithmeticCondition_131 H b 28 RelAevalAllRelData)
    (hx : x ≤ H^[n] b) :
    LtAddOneIffLogHeightSwapTheory.bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData x ≤ H^[n + 146] b := by
  unfold LtAddOneIffLogHeightSwapTheory.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hFPImpl | apply distCone | apply logHeightInProof_10
    | apply hSubmoduleLeM | apply hcomapEq | apply powBoundInProof_1770 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1188 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_110 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_110
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1860 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_47 x ≤ H^[n + 14] b := by
  unfold arithmeticAbelianHeights_47
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1276 {F : ℕ → ℕ} (hF : ArithmeticCondition_131 H b 9 F) {F' : ℕ → ℕ} (hF' : ArithmeticCondition_131 H b 17 F')
    (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_59 F F' x ≤ H^[n + 48] b := by
  unfold arithmeticAbelianHeights_59
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hF | apply hF' | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_1055 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_115 x ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_115
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1516 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_139 x ≤ H^[n + 13] b := by
  unfold arithmeticAbelianHeights_139
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1055 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1037 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_120 x y ≤ H^[n + 15] b := by
  unfold arithmeticAbelianHeights_120
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1244 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_127 x y ≤ H^[n + 33] b := by
  unfold arithmeticAbelianHeights_127
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply powBoundInProof_1516 h | apply powBoundInProof_1037 h | apply h.add_memInProof

theorem powBoundInProof_1336 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_91 x y ≤ H^[n + 41] b := by
  unfold arithmeticAbelianHeights_91
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1244 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem factorialLePow_27 (hx : x ≤ H^[n] b) :
    factorialInProof_130 x ≤ H^[n + 7] b := by
  unfold factorialInProof_130
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le
    | apply h.factorialLeExp | apply coordLeWithZero | apply addBound_22

theorem powBoundInProof_1147 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_118 x y ≤ H^[n + 6] b := by
  unfold arithmeticAbelianHeights_118
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_988 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_124 x y z ≤ H^[n + 13] b := by
  unfold arithmeticAbelianHeights_124
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1147 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1532 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_134 x y z ≤ H^[n + 19] b := by
  unfold arithmeticAbelianHeights_134
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_988 h
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1585 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_101 x y z ≤ H^[n + 30] b := by
  unfold arithmeticAbelianHeights_101
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1532 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1247 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_132 x y z ≤ H^[n + 43] b := by
  unfold arithmeticAbelianHeights_132
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1585 h
    | apply powBoundInProof_1147 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1426 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    arithmeticAbelianHeights_143 x y z u ≤ H^[n + 87] b := by
  unfold arithmeticAbelianHeights_143
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1247 h
    | apply powBoundInProof_1585 h | apply powBoundInProof_1147 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_953 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hvImpl : v ≤ H^[n] b) :
    arithmeticAbelianHeights_96 x y z u v ≤ H^[n + 178] b := by
  unfold arithmeticAbelianHeights_96
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1147 h
    | apply powBoundInProof_988 h | apply powBoundInProof_1532 h | apply powBoundInProof_1247 h
    | apply powBoundInProof_1426 h | apply h.add_memInProof | apply h.mulLeMax

theorem factorialLePow_40 (hx : x ≤ H^[n] b) :
    factorialInProof_127 x ≤ H^[n + 24] b := by
  unfold factorialInProof_127
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply powBoundInProof_1642 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp | apply coordLeWithZero | apply addBound_22

theorem powBoundInProof_1808 (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_82 x ≤ H^[n + 7] b := by
  unfold arithmeticAbelianHeights_82
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem factorialLePow_28 (hx : x ≤ H^[n] b) :
    factorialInProof_160 x ≤ H^[n + 9] b := by
  unfold factorialInProof_160
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem factorialLePow_20 (hx : x ≤ H^[n] b) :
    factorialInProof_120 x ≤ H^[n + 41] b := by
  unfold factorialInProof_120
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply factorialLePow_28 h
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem powBoundInProof_1220 {F : ℕ → ℕ} (hF : ArithmeticCondition_131 H b 17 F) (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_73 F x ≤ H^[n + 27] b := by
  unfold arithmeticAbelianHeights_73
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hF | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_1452 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_52 (x, y) ≤ H^[n + 29] b := by
  unfold arithmeticAbelianHeights_52
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1825 {FC : ℕ → ℕ} (hclosureImpl : ArithmeticCondition_131 H b 17 FC) (hx : x ≤ H^[n] b) :
    arithmeticAbelianHeights_130 FC x ≤ H^[n + 30] b := by
  unfold arithmeticAbelianHeights_130
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hclosureImpl | apply h.add_memInProof
    | apply h.mulLeMax

theorem powBoundInProof_1159 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_43 x y ≤ H^[n + 15] b := by
  unfold arithmeticAbelianHeights_43
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem maxLePow_20 {F : ℕ → ℕ} (hF : ArithmeticCondition_131 H b 281 F) (hx : x ≤ H^[n] b) :
    maxInProof_56 F x ≤ H^[n + 284] b := by
  unfold maxInProof_56
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem maxLePow_29 {naturalInProof_55 : ℕ → ℕ} (isHomogeneousInProof_97 : ArithmeticCondition_131 H b 19 naturalInProof_55) {F₁ : ℕ → ℕ} (hF₁ : ArithmeticCondition_131 H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : ArithmeticCondition_131 H b 51 F₂) {F₃ : ℕ → ℕ} (arithmeticCondition_168 : ArithmeticCondition_131 H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : ArithmeticCondition_131 H b 10 c₀) {F₄ : ℕ → ℕ} (arithmeticCondition_175 : ArithmeticCondition_131 H b 278 F₄) {naturalInProof_61 : ℕ → ℕ} (arithmeticCondition_177 : ArithmeticCondition_131 H b 30 naturalInProof_61)
    {naturalInProof_64 : ℕ → ℕ} (arithmeticCondition_181 : ArithmeticCondition_131 H b 46 naturalInProof_64) {naturalInProof_67 : ℕ → ℕ → ℕ} (arithmeticCondition_182 : ArithmeticCondition_173 H b 33 naturalInProof_67) {naturalInProof_77 : ℕ → ℕ → ℕ}
    (arithmeticCondition_184 : ArithmeticCondition_173 H b 18 naturalInProof_77) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    maxInProof_49 naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 x y z ≤ H^[n + 1677] b := by
  unfold maxInProof_49
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply isHomogeneousInProof_97
    | apply hF₁ | apply hF₂ | apply arithmeticCondition_168 | apply hc₀ | apply arithmeticCondition_175 | apply arithmeticCondition_177 | apply arithmeticCondition_181 | apply arithmeticCondition_182 | apply arithmeticCondition_184
    | apply maxLePow_20 h | apply h.add_memInProof | apply h.mulLeMax | apply max_le

theorem maxBoundLePow (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    maxBound_47 x y z u ≤ H^[n + 1680] b := by
  unfold maxBound_47
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply maxLePow_29 h
    | apply powBoundInProof_1751 h | apply sqrtLeExp h | apply powBoundInProof_1478 h
    | apply powBoundInProof_1383 h | apply powBoundInProof_954 h
    | apply powBoundInProof_1029 h | apply powBoundInProof_1412 h
    | apply powBoundInProof_1276 h | apply powBoundInProof_1188 h
    | apply powBoundInProof_1860 h | apply powBoundInProof_1336 h | apply factorialLePow_27 h
    | apply powBoundInProof_953 h | apply factorialLePow_40 h | apply powBoundInProof_1808 h
    | apply factorialLePow_20 h | apply powBoundInProof_1220 h | apply powBoundInProof_1452 h
    | apply powBoundInProof_1825 h | apply powBoundInProof_1159 h

theorem powBoundInProof_1375 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : ArithmeticCondition_173 H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : ArithmeticCondition_442 H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : ArithmeticCondition_173 H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : ArithmeticCondition_173 H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : ArithmeticCondition_131 H b 5 a₁) {MvPolynomialTotalDegreeCondition : ℕ → ℕ → ℕ → ℕ → ℕ} (hCt : ArithmeticCondition_499 H b 1683 MvPolynomialTotalDegreeCondition) {subalgebraValuationSubring : ℕ → ℕ}
    (hFc : ArithmeticCondition_131 H b 19 subalgebraValuationSubring) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    arithmeticAbelianHeights_78 J₀ F a' p₀ a₁ MvPolynomialTotalDegreeCondition subalgebraValuationSubring x y z ≤ H^[n + 3107] b := by
  unfold arithmeticAbelianHeights_78
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply hCt | apply hFc | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_381 {B : ℕ → ℕ} (hB : ArithmeticCondition_131 H b 4 B) {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : ArithmeticCondition_131 H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : ArithmeticCondition_131 H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    subgroupMaxBound B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold subgroupMaxBound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply powBoundInProof_1375 h | apply subgroupLePow h
    | apply powBoundInProof_567 h | apply powBoundInProof_903 h | apply maxBoundLePow h
    | apply powBoundInProof_1751 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_698 {G : ℕ → ℕ} (hG : ArithmeticCondition_131 H b 7 G) {F : ℕ → ℕ} (hF : ArithmeticCondition_131 H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : ArithmeticCondition_442 H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    arithmeticAbelianHeights_70 G F C x y z u ≤ H^[n + 3154] b := by
  unfold arithmeticAbelianHeights_70
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_1595 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_166 x y ≤ H^[n + 7] b := by
  unfold arithmeticAbelianHeights_166
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply coordLeWithZero

theorem powBoundInProof_1323 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_157 x y ≤ H^[n + 9] b := by
  unfold arithmeticAbelianHeights_157
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
    | apply coordLeWithZero

theorem powBoundInProof_1859 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : ArithmeticCondition_499 H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (arithmeticCondition_171 : ArithmeticCondition_499 H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    arithmeticAbelianHeights_154 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold arithmeticAbelianHeights_154
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hC₁ | apply arithmeticCondition_171
    | apply powBoundInProof_1595 h | apply powBoundInProof_1323 h | apply h.add_memInProof | apply h.mulLeMax

theorem powBoundInProof_748 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : ArithmeticCondition_499 H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (arithmeticCondition_171 : ArithmeticCondition_499 H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    arithmeticAbelianHeights_90 C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold arithmeticAbelianHeights_90
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hC₁
    | apply arithmeticCondition_171 | apply powBoundInProof_1859 h

theorem powBoundInProof_1258 {M₁ : ℕ → ℕ → ℕ} (hM₁ : ArithmeticCondition_173 H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : ArithmeticCondition_131 H b 6 M₂)
    {naturalInProof_74 : ℕ → ℕ} (arithmeticCondition_176 : ArithmeticCondition_131 H b 208 naturalInProof_74) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 x y ≤ H^[n + 299] b := by
  unfold arithmeticAbelianHeights_169
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply arithmeticCondition_176 | apply powBoundInProof_1323 h | apply h.mulLeMax

theorem powBoundInProof_682 {M₁ : ℕ → ℕ → ℕ} (hM₁ : ArithmeticCondition_173 H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : ArithmeticCondition_131 H b 3 M₂) {naturalInProof_74 : ℕ → ℕ}
    (arithmeticCondition_176 : ArithmeticCondition_131 H b 205 naturalInProof_74) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    arithmeticAbelianHeights_89 M₁ M₂ naturalInProof_74 x y ≤ H^[n + 601] b := by
  unfold arithmeticAbelianHeights_89
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply arithmeticCondition_176 | apply powBoundInProof_1258 h

end Arithmetic.AckermannBounds.PairFilterLogUpdateCommData
