import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

noncomputable section
namespace Arithmetic.E.RuleSystemTransfer

theorem xLePow_44 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem hQPowLePowLeft : ArithmeticAllDegreesFormCondition_21 := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hPowEqLeTrans_33 : (4000 : ℝ) ≤ t := by linarith [h.hLe_6, hsq, h2]
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have ht0Impl : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.factorialBound.hBBound
  have hPowEqOneLePow_36 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ ht1Impl
  have hl1Impl : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have hl2Impl : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.factorialBound.hPowLeJ
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := xLePow_44 (by positivity) hp
  have hJImpl : (0 : ℝ) < J := by linarith [h.factorialBound.powBoundInProof_9]
  refine ⟨hPowEqLeTrans_33, (pow_le_pow_right₀ ht1Impl hb).trans hl1Impl, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right hl2Impl (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJImpl).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.factorialBound.logBound_7
    rw [Real.exp_neg]
    exact inv_anti₀ hJImpl hle

end Arithmetic.E.RuleSystemTransfer
