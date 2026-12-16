module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.DepthProfiles.OneLeIic
public import P.GaloisPrimeEstimates.DepthProfiles.IocLeLog
public import P.GaloisPrimeEstimates.DepthProfiles.MaxLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane

open Real Filter

theorem iicEqIoc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem iicBound_2 {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (hsmImpl : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (hZImpl : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (regularizedLog ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          regularizedLog (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have homogeneousComponentMemMove := iocLeLog (κ := regularizedLog)
    (fun y₀ y₁ h₀ h₁ => maxLog h₀ h₁) hx0 hlo hhi hZImpl
  rw [iicEqIoc, iicEqIoc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) homogeneousComponentMemMove
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem unfoldIsLittleOLogRpowRpowAtTop : LamCondition_6 := by
  unfold LamCondition_6 AtTopIicCondition_2
  intro hW hH hClosureMembership hC hR δ hδ
  obtain ⟨c, c', subalgebraMatrixOfReal, cH, hc, C, hASImpl⟩ := oneLeIic hW hH hClosureMembership hC hR
  obtain ⟨D, m₀, hP⟩ := logBound_174 c c' subalgebraMatrixOfReal cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have differentiableOnEqExp := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [differentiableOnEqExp, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have hPowLeX_3 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hPowEqLeTrans_44 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hs2Impl : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hPowLeX_3
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have hsmImpl : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hmxImpl : (m : ℝ) ≤ x := by nlinarith
  have hPowEqLeMulOfOneLeLeft_2 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have hFindEqFindMin : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt hPowEqLeTrans_44
    exact_mod_cast h.trans hsmImpl
  obtain ⟨P, hIic_2⟩ := hP m hFindEqFindMin
  have hExpIdentity_10 : 2 ≤ Real.exp (P.L * P.g.η) := P.hExpBound_2
  have hLtOfLtOfLeIdentity_19 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have hZ1 : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hExpIdentity_10) (sq_nonneg (m : ℝ))]
  have homogeneousComponentMemMove := iicBound_2 (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) hsmImpl hms hZ1
  have hat := hASImpl m P
  have hmainImpl : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left hPowEqLeMulOfOneLeLeft_2 hLtOfLtOfLeIdentity_19.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log hLtOfLtOfLeIdentity_19 h
  have hLe_53 : 2 ≤ P.ℓ := P.hLe_19
  have hPowEqPowNonneg_4 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have hPowNePowNeZero : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have hBoundedDegreeIdentity_5 : P.ℓ ≤ |D| * log x :=
    hIic_2.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 hmxImpl) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have hLogLeLx : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg hLogLeLx _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have hpowImpl : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) hBoundedDegreeIdentity_5 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.sBound_2).trans P.logBound_34
  have hs0Impl : 0 < √x := by linarith
  have hE1 : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hPowEqPowNonneg_4) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) hPowEqPowNonneg_4) hs0Impl hsmImpl)
  have hE2Impl : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add hE1 hE2Impl
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end ZeroFreeHalfPlane
