module

public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames

@[expose] public section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.He'0HrTheory

theorem powLeSubmodule_6 {h N M n r r' ρ logBound_706 C₁ C₃ E D valuationSubringSubmodule valuationSubringInProof_5 addCasesSym submoduleInProof_105 S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (hMulBound_59 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (hValuePos_48 : 0 ≤ logBound_706) (hC₁ : 0 ≤ C₁) (hValuePos_31 : 0 ≤ C₃)
    (hE : 0 ≤ E) (hL0Impl : 0 ≤ L) (hL1Impl : L ≤ 1)
    (hD : D ≤ h * valuationSubringSubmodule * (eq * L) + logBound_706 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (hSW : S * valuationSubringSubmodule = valuationSubringInProof_5) (hSubmoduleEqValuationSubring : addCasesSym + submoduleInProof_105 = valuationSubringInProof_5)
    (hValueNonneg_137 : 0 ≤ addCasesSym) (maximalIdealValuation_2 : addCasesSym ≤ M * (r' + 1) * r) (hSubmoduleNonneg : 0 ≤ submoduleInProof_105) (hWp : submoduleInProof_105 ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (heImpl : eq - e' ≤ 3 * r' + 2 * n) (hEALeEq : eA ≤ eq) (germInProof_15 : eq - eA ≤ (logBound_706 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (logBound_706 * r + 1) + h - h * addCasesSym * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * submoduleInProof_105) * (eA * L) +
        ((6 * A + 11 + 2 * logBound_706) + C₁ * (A + 2) * (logBound_706 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have hM0Impl : 0 ≤ M := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hn0Impl : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have hAddBound_16 : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg hM0Impl hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh hM0Impl) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB inlInr
  have h1 : S * D ≤ h * (addCasesSym + submoduleInProof_105) * (eq * L) + logBound_706 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ logBound_706 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hValuePos_48 hh) hM0Impl) hF
    calc S * D ≤ S * (h * valuationSubringSubmodule * (eq * L) + logBound_706 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * valuationSubringSubmodule) * (eq * L) + S * (logBound_706 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * valuationSubringSubmodule) * (eq * L) + (r' + 1) * (logBound_706 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (addCasesSym + submoduleInProof_105) * (eq * L) + logBound_706 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [hSW, ← hSubmoduleEqValuationSubring]; ring
  have h2 : h * addCasesSym * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) hL1Impl
      linarith
    have a2 : addCasesSym ≤ M * (r' + 1) * n := maximalIdealValuation_2.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * addCasesSym * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) hL0Impl)
            (mul_nonneg hh (mul_nonneg hMr hn0Impl))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * submoduleInProof_105 * ((eq - eA) * L) ≤ (logBound_706 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (logBound_706 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) hL1Impl
      linarith
    have a2 : submoduleInProof_105 ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * submoduleInProof_105 * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((logBound_706 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) hL0Impl)
            (mul_nonneg hh (mul_nonneg hMr hn0Impl))
      _ = (logBound_706 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (logBound_706 * r + 1) ≤
      C₁ * (A + 2) * (logBound_706 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : logBound_706 * r + 1 ≤ (logBound_706 + 1) * n := by
      have : logBound_706 * r ≤ logBound_706 * n := mul_le_mul_of_nonneg_left hrn hValuePos_48
      linarith
    have a0 : 0 ≤ logBound_706 * r + 1 := by have := mul_nonneg hValuePos_48 hr; linarith
    have a3 : ρ * (logBound_706 * r + 1) ≤ (A + 2) * n * ((logBound_706 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) hn0Impl)
    calc C₁ * h * (M * (r' + 1)) * ρ * (logBound_706 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (logBound_706 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((logBound_706 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (logBound_706 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have h6Impl : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg hValuePos_31 hh) hMr) inlInr)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + logBound_706) + C₁ * (A + 2) * (logBound_706 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ logBound_706 + 1)
    have := mul_nonneg hValuePos_31 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAddBound_16 hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 inlInr
  have e2 := mul_le_mul_of_nonneg_left h2 inlInr
  have e3Impl := mul_le_mul_of_nonneg_left h3 inlInr
  have e4 := mul_le_mul_of_nonneg_left h4 inlInr
  have e5 := mul_le_mul_of_nonneg_left h5 inlInr
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.He'0HrTheory
