import Mathlib

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.TsumEqZeroAddTsumSubTheory

private theorem summableGtPow_14 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem coeffIdentity_274 {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem sumLeNorm_7 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := summableGtPow_14 hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem sumLeNorm_4 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have ht1Impl : ‖t‖ < 1 := by linarith
  have hS := summableGtPow_14 hc hs1
  have hT := summableGtPow_14 hc ht1Impl
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have hgeom : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have htermImpl : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ htermImpl).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem coeffNeZero_23 {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (hz0Impl : ∀ n < -(k : ℤ), z.coeff n = 0)
    (hz1Impl : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [coeffIdentity_274 hz0Impl hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := sumLeNorm_7 (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => hz1Impl _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem eq_of_mul_eq_mul {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (hz0Impl : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (hz1Impl : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (ht0Impl : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set subIffAsIdeal : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with hcyImpl
  set zeroLocusGt : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have hMulEqBy_79 : ∀ j, ‖subIffAsIdeal j‖ ≤ 1 := fun j => hy1 _
  have hAevalEqMapMul : ∀ j, ‖zeroLocusGt j‖ ≤ 1 := fun j => hz1Impl _
  have hTsumEqZeroAdd : subIffAsIdeal 0 = 1 := by simp [hcyImpl, hy]
  have hCastZeroIdentity_2 : zeroLocusGt 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [coeffIdentity_274 hy0 hs0, coeffIdentity_274 hy0 ht0Impl, coeffIdentity_274 hz0Impl hs0,
    coeffIdentity_274 hz0Impl ht0Impl] at h
  set univFilter_12 := ∑' k : ℕ, subIffAsIdeal k * s ^ k
  set PosDefCondition := ∑' k : ℕ, subIffAsIdeal k * t ^ k
  set ZsImpl := ∑' k : ℕ, zeroLocusGt k * s ^ k
  set IsIntegralSubgroupCondition := ∑' k : ℕ, zeroLocusGt k * t ^ k
  have heightLeFinrank : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have htzImpl : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ ht0Impl]; congr 1; push_cast; ring
  rw [heightLeFinrank, htzImpl] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have hvImpl : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ ht0Impl
  have key : s * univFilter_12 * IsIntegralSubgroupCondition = t * PosDefCondition * ZsImpl := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * univFilter_12 * IsIntegralSubgroupCondition - t * PosDefCondition * ZsImpl) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu hvImpl)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have finsuppSingle_53 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have b1Impl : ‖univFilter_12 - 1‖ ≤ 1 / 19 := by
    have := sumLeNorm_7 hMulEqBy_79 (s := s) (by linarith); rw [hTsumEqZeroAdd] at this
    exact this.trans (finsuppSingle_53 s hs')
  have b2Impl : ‖IsIntegralSubgroupCondition - 1‖ ≤ 1 / 19 := by
    have := sumLeNorm_7 hAevalEqMapMul (s := t) (by linarith); rw [hCastZeroIdentity_2] at this
    exact this.trans (finsuppSingle_53 t ht')
  have b3Impl : ‖ZsImpl - 1‖ ≤ 1 / 19 := by
    have := sumLeNorm_7 hAevalEqMapMul (s := s) (by linarith); rw [hCastZeroIdentity_2] at this
    exact this.trans (finsuppSingle_53 s hs')
  have l1 : ‖PosDefCondition - univFilter_12‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact sumLeNorm_4 hMulEqBy_79 hs' ht'
  have l2Impl : ‖ZsImpl - IsIntegralSubgroupCondition‖ ≤ 10 / 9 * ‖s - t‖ := sumLeNorm_4 hAevalEqMapMul hs' ht'
  have hUnivFilterEqBy_2 : 18 / 19 ≤ ‖univFilter_12‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - univFilter_12); simp at this
    rw [norm_sub_rev] at b1Impl; linarith [norm_sub_rev (1 : ℂ) univFilter_12]
  have hUnivFilterEqBy_3 : ‖univFilter_12‖ ≤ 20 / 19 := by
    have := norm_le_insert' univFilter_12 1; simp at this; linarith
  have hNormEqBy_38 : 18 / 19 ≤ ‖IsIntegralSubgroupCondition‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - IsIntegralSubgroupCondition); simp at this
    linarith [norm_sub_rev (1 : ℂ) IsIntegralSubgroupCondition]
  have hNormEqBy_32 : ‖ZsImpl‖ ≤ 20 / 19 := by
    have := norm_le_insert' ZsImpl 1; simp at this; linarith
  have toFunInvFun_2 : (s - t) * (univFilter_12 * IsIntegralSubgroupCondition) = t * ((PosDefCondition - univFilter_12) * ZsImpl + univFilter_12 * (ZsImpl - IsIntegralSubgroupCondition)) := by
    linear_combination key
  have hn := congrArg norm toFunInvFun_2
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(PosDefCondition - univFilter_12) * ZsImpl + univFilter_12 * (ZsImpl - IsIntegralSubgroupCondition)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖PosDefCondition - univFilter_12‖ * ‖ZsImpl‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 hNormEqBy_32 (norm_nonneg _) (by positivity)
    have e2 : ‖univFilter_12‖ * ‖ZsImpl - IsIntegralSubgroupCondition‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul hUnivFilterEqBy_3 l2Impl (norm_nonneg _) (by norm_num)
    linarith
  have hprodImpl : 18 / 19 * (18 / 19) ≤ ‖univFilter_12‖ * ‖IsIntegralSubgroupCondition‖ :=
    mul_le_mul hUnivFilterEqBy_2 hNormEqBy_38 (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖univFilter_12‖ * ‖IsIntegralSubgroupCondition‖) :=
          mul_le_mul_of_nonneg_left hprodImpl (norm_nonneg _)
      _ = ‖t‖ * ‖(PosDefCondition - univFilter_12) * ZsImpl + univFilter_12 * (ZsImpl - IsIntegralSubgroupCondition)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.TsumEqZeroAddTsumSubTheory
