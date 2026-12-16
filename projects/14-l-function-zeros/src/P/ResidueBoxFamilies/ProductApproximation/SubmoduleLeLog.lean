module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory

theorem submoduleLeLog {h n r eA e' H M₀ N₃ W submoduleInProof_53 Wf E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (hOneBound_23 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (heImpl : eA - n ≤ e') (hEABound : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (isNilpotentInProof_21 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ submoduleInProof_53 + r * M₀) (hMulLeH : r * eA ≤ H)
    (hSubmoduleNonneg_2 : 0 ≤ submoduleInProof_53) (hWr : submoduleInProof_53 ≤ r * (H * M₀)) (hWfImpl : Wf ≤ e' * submoduleInProof_53)
    (hΘ : 100 ≤ Θ) (hDLeMul_2 : D ≤ h * Θ) (hHBound_5 : H ≤ Θ) (hMBound_10 : M₀ ≤ Θ) (hLogBound_64 : N₃ ≤ Θ ^ 301) (hNBound_8 : n ≤ Θ)
    (realInProof_72 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * submoduleInProof_53 - Wf) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * Wf * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * submoduleInProof_53 - Wf) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have hL0Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1Impl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have hH0 : 0 ≤ H := by linarith
  have inlInr : 0 ≤ N₃ := by linarith
  have hM0Impl : 0 ≤ M₀ := by linarith
  have listHeightLog : 0 ≤ h := by linarith
  have hn0Impl : 0 ≤ n := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have germInProof_15 : 0 ≤ eA := le_trans he0 hEABound
  have housePhase : 0 ≤ H * M₀ := mul_nonneg hH0 hM0Impl
  have hLogEqMulNonneg_2 : 0 ≤ h * L2 := mul_nonneg listHeightLog hL0Impl.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 hL0Impl.le) (mul_le_mul_of_nonneg_right hEABound hL0Impl.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε hn0Impl)) isNilpotentInProof_21
  have hC0Impl : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC listHeightLog) housePhase) inlInr
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) hC0Impl
  have a1 := mul_le_mul_of_nonneg_left hD hH0
  have b1Impl := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg listHeightLog germInProof_15) hL0Impl.le)
  have c1 : submoduleInProof_53 * (eA - e') ≤ submoduleInProof_53 * n := mul_le_mul_of_nonneg_left (by linarith) hSubmoduleNonneg_2
  have c2 : submoduleInProof_53 ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn housePhase)
  have c3Impl : submoduleInProof_53 * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 hn0Impl
  have ofNatCond := mul_le_mul_of_nonneg_left (c1.trans c3Impl) hLogEqMulNonneg_2
  have d1 := mul_le_mul_of_nonneg_left hMulLeH (mul_nonneg hLogEqMulNonneg_2 hM0Impl)
  have hClosedBallMembership : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg listHeightLog housePhase) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right hL1Impl.le hClosedBallMembership
  have e2 := mul_le_mul_of_nonneg_right (hL1Impl.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg listHeightLog housePhase)
  have hMaxEqMaxLe : 1 ≤ M₀ * n ^ 2 := by nlinarith only [hOneBound_23, hn2]
  have e3Impl := mul_le_mul_of_nonneg_left hMaxEqMaxLe (mul_nonneg hH0 listHeightLog)
  have hX : H * (D + h) - h * (e' * submoduleInProof_53 - Wf) * L2 - h * Wf * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, b1Impl, ofNatCond, d1, e1, e2, e3Impl]
  have hX' := mul_le_mul_of_nonneg_left hX inlInr
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * submoduleInProof_53 - Wf) * L2 :=
    mul_nonneg (mul_nonneg listHeightLog (by linarith)) hL0Impl.le
  have hMulEqLeMulOfOneLeRight_16 : h ≤ h * Θ := le_mul_of_one_le_right listHeightLog hOneStrictBound_2
  have isHomogeneousTotalDegree_4 : D + h ≤ 2 * h * Θ := by linarith only [hDLeMul_2, hMulEqLeMulOfOneLeRight_16]
  have hMulEqMulNonneg_62 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) hFrameIdentity_4
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left isHomogeneousTotalDegree_4 hH0).trans (mul_le_mul_of_nonneg_right hHBound_5 hMulEqMulNonneg_62)
  have p2 : N₃ * (H * (D + h) - h * (e' * submoduleInProof_53 - Wf) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) inlInr
  have p3Impl : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right hLogBound_64 (mul_nonneg hFrameIdentity_4 hMulEqMulNonneg_62)
  have q1Impl : C₂ * H ≤ Θ * Θ := mul_le_mul realInProof_72 hHBound_5 hH0 hFrameIdentity_4
  have q2Impl : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul q1Impl hMBound_10 hM0Impl (mul_nonneg hFrameIdentity_4 hFrameIdentity_4)
  have q3Impl : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul q2Impl hLogBound_64 inlInr (mul_nonneg (mul_nonneg hFrameIdentity_4 hFrameIdentity_4) hFrameIdentity_4)
  have q4Impl : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hn0Impl hNBound_8 2
  have q5 : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul q3Impl q4Impl (sq_nonneg n) (by positivity)
  have q6 := mul_le_mul_of_nonneg_left q5 (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hOfRealEqDet := mul_le_mul_of_nonneg_left r1 listHeightLog
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
  have addBound : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have zMod_4 := mul_le_mul_of_nonneg_left r2 (mul_nonneg listHeightLog (pow_nonneg hFrameIdentity_4 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at q6
  rw [s1] at p3Impl
  rw [addBound]
  linarith only [p2, p3Impl, f1, q6, hOfRealEqDet, zMod_4]

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory
