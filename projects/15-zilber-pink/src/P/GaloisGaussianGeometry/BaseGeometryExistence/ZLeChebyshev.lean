module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace ZeroFreeHalfPlane

open Real Filter

theorem iocEqChebyshev (Z : ℝ) (hZImpl : 0 ≤ Z) :
    ∑ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, Real.log p =
      Chebyshev.theta (4 * Z) - Chebyshev.theta Z := by
  have hle : ⌊Z⌋₊ ≤ ⌊4 * Z⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Chebyshev.theta, Chebyshev.theta, eq_sub_iff_add_eq, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, add_comm, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]

theorem zLeChebyshev : ∀ᶠ Z : ℝ in atTop,
    Z ≤ Chebyshev.theta (4 * Z) - Chebyshev.theta Z := by
  have h1 : (fun Z : ℝ => Real.log (4 * Z + 2)) =o[atTop] id := by
    have := Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_atTop_add_const_right _ 2 (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
    refine this.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 6 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZImpl
    simp only [Function.comp_apply, id, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have h2 : (fun Z : ℝ => √Z * Real.log (4 * Z)) =o[atTop] id := by
    have hl : (fun Z : ℝ => Real.log (4 * Z)) =o[atTop] fun Z => Z ^ (1 / 2 : ℝ) := by
      have hsum : (fun Z : ℝ => Real.log (4 * Z)) =ᶠ[atTop] fun Z => Real.log 4 + Real.log Z := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZImpl
        rw [Real.log_mul (by norm_num) hZImpl.ne']
      refine Asymptotics.IsLittleO.congr' ?_ hsum.symm (Filter.EventuallyEq.refl _ _)
      refine Asymptotics.IsLittleO.add ?_ (isLittleO_log_rpow_atTop (by norm_num))
      refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
      exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have := (Asymptotics.isBigO_refl (fun Z : ℝ => √Z) atTop).mul_isLittleO hl
    refine this.congr' (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Z hZImpl
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hZImpl (by norm_num)]
    norm_num
  have h3 := (h1.add (h2.const_mul_left 4)).def (c := 1 / 4) (by norm_num)
  filter_upwards [h3, eventually_ge_atTop (6 : ℝ)] with Z hZImpl hZ1
  have hgeImpl := Chebyshev.theta_ge' (x := 4 * Z) (by linarith)
  have hle := Chebyshev.theta_le_log4_mul_x (x := Z) (by linarith)
  have hltInProof : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2Impl : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLogEqLogNonneg : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hsq : √(4 * Z) = 2 * √Z := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [id, Real.norm_eq_abs] at hZImpl
  have hNormEqLtOfLeOfLt_3 : 0 ≤ Real.log (4 * Z + 2) := Real.log_nonneg (by linarith)
  have hExpIdentity_7 : 0 ≤ √Z * Real.log (4 * Z) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hZImpl
  rw [hsq] at hgeImpl
  nlinarith

end ZeroFreeHalfPlane
