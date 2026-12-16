module

public import P.BoxTileEstimates.ModulusFrames.Frame

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DivInvEqMulDivDivTheory

theorem submoduleBound_44 {S submoduleInProof_35 T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ submoduleInProof_35) (cardInProof_125 : submoduleInProof_35 ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (hL0Impl : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) * Real.log (2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      submoduleInProof_35 * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hCardEqCardLeUniv : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have hPowEqLeTrans_10 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * submoduleInProof_35 * S ^ k + 2) ≤ 8 * submoduleInProof_35 * S ^ (k + 7) := by
    have h1 : 2 * submoduleInProof_35 * S ^ k + 2 ≤ 4 * submoduleInProof_35 * S ^ k := by nlinarith
    calc L * (2 * submoduleInProof_35 * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * submoduleInProof_35 * S ^ k) := by gcongr
      _ = 8 * submoduleInProof_35 * S ^ (k + 7) := by ring
  have hA0Impl : 1 ≤ L * (2 * submoduleInProof_35 * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * submoduleInProof_35 * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ submoduleInProof_35) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le hL0Impl h2
  have hx : 2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * submoduleInProof_35 * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * submoduleInProof_35 * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * submoduleInProof_35 * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have differentiableOnEqExp : Real.log (2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * submoduleInProof_35 * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have hLogIdentity_3 : Real.log (16 * submoduleInProof_35 * S ^ (k + 17)) = Real.log 16 + Real.log submoduleInProof_35 + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hLogEqLogLeSubOneOfPos_11 : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have hGLeLamIdentity : Real.log submoduleInProof_35 ≤ S := (Real.log_le_log (by linarith) cardInProof_125).trans (hT.trans hz)
  have hLogBound_44 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqLogNonneg_40 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLogIdentity_8 : Real.log (2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left hLogBound_44 (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have frameInProof_2 : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) * Real.log (2 * (L * (2 * submoduleInProof_35 * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * submoduleInProof_35 * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact hLogIdentity_8.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (submoduleInProof_35 * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (submoduleInProof_35 * S ^ (2 * k + 27)) := by gcongr
    _ = submoduleInProof_35 * S ^ (2 * k + 30) := by ring

theorem submoduleLePow_17 {S M submoduleInProof_35 β : ℝ} (hSqrt_36 hSqrt_37 : ℕ) (hSBound_3 : 100 ≤ S) (inlInr : 0 ≤ submoduleInProof_35) (hNM : submoduleInProof_35 ≤ M)
    (hAddBound_15 : 1 ≤ β) :
    2 * M * β * S ^ hSqrt_36 + 2 * submoduleInProof_35 * β * S ^ hSqrt_37 + submoduleInProof_35 * S ^ (2 * hSqrt_37 + 30) ≤
      2 * M * β * S ^ (hSqrt_36 + 2 * hSqrt_37 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hpowImpl : ∀ m, m + 1 ≤ hSqrt_36 + 2 * hSqrt_37 + 33 → S ^ m * 100 ≤ S ^ (hSqrt_36 + 2 * hSqrt_37 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left hSBound_3 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (hSqrt_36 + 2 * hSqrt_37 + 33) := pow_le_pow_right₀ hS1 hm
  have filterInProof_54 : 0 < β := by linarith
  have hM0Impl : 0 ≤ M := inlInr.trans hNM
  have lamInProof_93 : 0 ≤ M * β := mul_nonneg hM0Impl filterInProof_54.le
  have hMulMemO : 0 ≤ submoduleInProof_35 * β := mul_nonneg inlInr filterInProof_54.le
  have hP0 : 0 ≤ S ^ (hSqrt_36 + 2 * hSqrt_37 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (hpowImpl hSqrt_36 (by omega)) lamInProof_93
  have p2 := mul_le_mul_of_nonneg_left (hpowImpl hSqrt_37 (by omega)) hMulMemO
  have p3Impl := mul_le_mul_of_nonneg_left (hpowImpl (2 * hSqrt_37 + 30) (by omega)) inlInr
  have primrecGtPair := mul_le_mul_of_nonneg_right hNM (mul_nonneg filterInProof_54.le hP0)
  have hSubmoduleEqLeMulOfOneLeRight : submoduleInProof_35 ≤ M * β := hNM.trans (le_mul_of_one_le_right hM0Impl hAddBound_15)
  have primrecGt := mul_le_mul_of_nonneg_right hSubmoduleEqLeMulOfOneLeRight hP0
  have mulVecAddMulVecSmul := mul_nonneg lamInProof_93 hP0
  linarith

theorem powBoundInProof_788 {Λ M β S : ℝ} (hSBound_3 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have hdivImpl : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left hSBound_3 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [hdivImpl 4 le_rfl, hdivImpl 5 (by norm_num), hdivImpl 8 (by norm_num)]

end ArtinLSeries.DivInvEqMulDivDivTheory

end
