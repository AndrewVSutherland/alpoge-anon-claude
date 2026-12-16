module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def upperHalfPlaneHalfPos (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk ((τ.im / 2 : ℝ) * Complex.I) (by simpa using half_pos τ.im_pos)

private lemma periodicStrictBound {p : ℕ} (hp : 0 < p) (τ : ℍ) :
    ‖Function.Periodic.qParam p (τ : ℂ)‖ < ‖Function.Periodic.qParam p (upperHalfPlaneHalfPos τ : ℂ)‖ := by
  have hτ := τ.im_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_lt_exp]
  simp only [upperHalfPlaneHalfPos, UpperHalfPlane.coe_mk, mul_im, ofReal_re, Complex.I_im, ofReal_im,
    Complex.I_re, mul_one, mul_zero, add_zero, UpperHalfPlane.coe_im]
  rw [div_lt_div_iff_of_pos_right hp']
  nlinarith [Real.pi_pos]

private lemma summableGtPowerSeries {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (hf : HasSumPowerSeriesCondition p A f φ) (τ : ℍ) :
    Summable fun n => ‖PowerSeries.coeff n φ * Function.Periodic.qParam p (τ : ℂ) ^ n‖ := by
  set q := Function.Periodic.qParam p (τ : ℂ)
  set q' := Function.Periodic.qParam p (upperHalfPlaneHalfPos τ : ℂ)
  have hlt : ‖q‖ < ‖q'‖ := periodicStrictBound hp τ
  have hq' : 0 < ‖q'‖ := (norm_nonneg q).trans_lt hlt
  obtain ⟨C, hC⟩ :=
    ((hf (upperHalfPlaneHalfPos τ)).summable.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  set ρ := ‖q‖ / ‖q'‖
  have kInProof : 0 ≤ ρ := div_nonneg (norm_nonneg _) hq'.le
  have algebraMapInProof_148 : ρ < 1 := (div_lt_one hq').2 hlt
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one kInProof algebraMapInProof_148).mul_left C)
  have hn := hC ⟨n, rfl⟩
  have heq : ‖PowerSeries.coeff n φ * q ^ n‖ = ‖PowerSeries.coeff n φ * q' ^ n‖ * ρ ^ n := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, mul_assoc, mul_div_cancel₀ _
      (pow_ne_zero _ hq'.ne')]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg kInProof _)

theorem HasSumPowerSeriesCondition.algebraMapInProof_6 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (c : ℂ)
    (h : HasSumPowerSeriesCondition p A f φ) : HasSumPowerSeriesCondition p A (fun τ => c * f τ) (PowerSeries.C c * φ) := by
  intro τ
  convert (h τ).mul_left c using 1
  · funext n
    rw [PowerSeries.coeff_C_mul, mul_assoc]
  · ring

theorem HasSumPowerSeriesCondition.add {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : HasSumPowerSeriesCondition p A f φ)
    (hg : HasSumPowerSeriesCondition p A g ψ) : HasSumPowerSeriesCondition p A (fun τ => f τ + g τ) (φ + ψ) := by
  intro τ
  convert (hf τ).add (hg τ) using 1
  · funext n
    rw [map_add, add_mul]
  · ring

theorem HasSumPowerSeriesCondition.intermediateFieldGt {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : HasSumPowerSeriesCondition p A f φ)
    (hg : HasSumPowerSeriesCondition p A g ψ) : HasSumPowerSeriesCondition p A (fun τ => f τ - g τ) (φ - ψ) := by
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · funext n
    rw [map_sub, sub_mul]
  · ring

theorem HasSumPowerSeriesCondition.mul {p A B : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hf : HasSumPowerSeriesCondition p A f φ) (hg : HasSumPowerSeriesCondition p B g ψ) :
    HasSumPowerSeriesCondition p (A + B) (fun τ => f τ * g τ) (φ * ψ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  have ha := summableGtPowerSeries hp hf τ
  have hb := summableGtPowerSeries hp hg τ
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm
  have hPrimesLog := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [(hf τ).tsum_eq, (hg τ).tsum_eq] at hPrimesLog
  convert hs.hasSum using 1
  · funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
    ring
  · rw [← hPrimesLog, pow_add]
    ring

theorem HasSumPowerSeriesCondition.powerSeries_6 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hf : HasSumPowerSeriesCondition p A f φ)
    (B : ℕ) : HasSumPowerSeriesCondition p (A + B) f (PowerSeries.X ^ B * φ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  refine (hasSum_nat_add_iff' B).mp ?_
  have hzeroImpl : ∑ i ∈ Finset.range B, PowerSeries.coeff i (PowerSeries.X ^ B * φ) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hBi : ¬ B ≤ i := by simpa using hi
      simp [PowerSeries.coeff_X_pow_mul', hBi]
  rw [hzeroImpl, sub_zero]
  convert (hf τ).mul_left (q ^ B) using 1
  · funext n
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      pow_add]
    ring
  · rw [pow_add]
    ring

theorem HasSumPowerSeriesCondition.pow {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (hf : HasSumPowerSeriesCondition p A f φ) (k : ℕ) : HasSumPowerSeriesCondition p (k * A) (fun τ => f τ ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    intro τ
    simp only [pow_zero, zero_mul, mul_one, PowerSeries.coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [pow_succ]
    exact ih.mul hp hf

end Corollaries
