module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeOne

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory

theorem powBoundInProof_713 {h N M L P C D MatrixMulApplyCondition matrixE n T logLeNatAbs : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * MatrixMulApplyCondition) (hEb : 0 ≤ MatrixMulApplyCondition) (hLe_102 : 0 ≤ matrixE)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ logLeNatAbs) (hT : T ^ 6 * logLeNatAbs * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1) + h) + T ^ 6 * logLeNatAbs) +
        3 * T ^ 6 * logLeNatAbs ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) := by
  have inlInr : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hM0Impl : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have hC0Impl : 0 ≤ C := by linarith
  have hn0Impl : 0 ≤ n := by linarith
  have hAevalGtElim : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le inlInr) hM0Impl) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * MatrixMulApplyCondition := by
    have hAddEqMulNonneg_14 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg inlInr hP0) hK0
    have := mul_le_mul_of_nonneg_left hD hAddEqMulNonneg_14
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * MatrixMulApplyCondition) := this
      _ = h * N * M * (1200 * n + 1) * P * MatrixMulApplyCondition := by ring
  have lieInProof_141 : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have hAddIdentity_436 : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have hMulEqMulNonneg_71 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg inlInr hP0) hh.le
    have := mul_le_mul_of_nonneg_left lieInProof_141 hMulEqMulNonneg_71
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have subgroupInProof_18 : 0 ≤ T ^ 6 * logLeNatAbs := mul_nonneg (by positivity) hlg
  have hSubmoduleLeH : T ^ 6 * logLeNatAbs ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hPowEqDivNonneg_5 : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * logLeNatAbs) + 3 * (T ^ 6 * logLeNatAbs) ≤ h * N * M * (1200 * n + 1) * P := by
    have hHDvdAlgebraMap : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left hAddIdentity_436 (mul_nonneg inlInr hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * logLeNatAbs) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left hSubmoduleLeH inlInr
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left hPowEqDivNonneg_5 hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have a4Impl : 0 ≤ N * h := mul_nonneg inlInr hh.le
    linarith
  have hE : 0 ≤ MatrixMulApplyCondition + n * matrixE + n := by nlinarith [mul_nonneg hn0Impl hLe_102]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) :=
    mul_nonneg (mul_nonneg hh.le inlInr) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) =
        h * N * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) =
        h * N * (10 ^ 12 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have hinImpl : MatrixMulApplyCondition + 1202 * n * C * (matrixE + 1) + 2 ≤ 1562500 * (C + 1) * (MatrixMulApplyCondition + n * matrixE + n) := by
    nlinarith [mul_nonneg hC0Impl hEb, mul_nonneg (mul_nonneg hn0Impl hC0Impl) hLe_102, mul_nonneg hn0Impl hLe_102,
      mul_nonneg hn0Impl hC0Impl]
  have hfin := mul_le_mul_of_nonneg_left hinImpl hAevalGtElim
  have e3Impl : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1))) =
      1202 * n * C * (matrixE + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have e4 : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1) + h) +
      T ^ 6 * logLeNatAbs) + 3 * T ^ 6 * logLeNatAbs = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (matrixE + 1))) + N * (P * h) +
      (N * (T ^ 6 * logLeNatAbs) + 3 * (T ^ 6 * logLeNatAbs)) := by ring
  have e5 : h * N * M * (1200 * n + 1) * P * (MatrixMulApplyCondition + 1202 * n * C * (matrixE + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * MatrixMulApplyCondition + 1202 * n * C * (matrixE + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [e4, e3Impl]
  linarith

end ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory
