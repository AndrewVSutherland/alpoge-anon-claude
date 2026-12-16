module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Real

private theorem lamHk : LamExpCondition_2 := by
  intro k lam δ J hk hδ hJImpl hlam
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have hLamNonneg_2 : 0 < lam := (exp_pos _).trans_le hlam
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) hLamNonneg_2]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le hJImpl).trans hL) hk'.le)
  have hPowEqLam : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log hLamNonneg_2]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hq1Impl : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have logInProof_150 : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast hq1Impl, ?_, ?_, logInProof_150, fun C₀ hC₀ => ?_⟩
  · rw [← hPowEqLam]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, hPowEqLam, pow_mul]; norm_num
  · have hq0Impl : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le hq1Impl
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA logInProof_150 (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log hq0Impl]

private theorem hkExp : LogExpCondition := by
  intro k δ J hk hJImpl
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have hMap_2 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have hPowEqExp_5 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have hIdealIdentity_2 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have hCardIdentity_5 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast hMap_2.trans hIdealIdentity_2, hIdealIdentity_2, ?_, ?_⟩
  · rw [← hPowEqExp_5, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) hCardIdentity_5 _
  · rw [← hPowEqExp_5]
    exact pow_le_pow_left₀ (by positivity) hIdealIdentity_2 _

theorem lamHkHkExp : ArithmeticCondition_155 := ⟨lamHk, hkExp⟩

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
