module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open Real

private lemma valuePos_64 (x k : ℤ) : 0 < natAbsPrimeFactors x k := by
  unfold natAbsPrimeFactors
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma maxCRelation_2 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have h6Impl := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have prodEqMul := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma maxIdentity_12 (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma castRingHomIdentity_22 (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma logBound_31 {δ s : ℝ} (hValueNonneg : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ hValueNonneg]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' hValueNonneg.ne', log_exp]

theorem minMinLeRight_2 : CorollariesCondition_127 := by
  intro finrankLog_3 hUp hCompInProof_15 δ' hLe_2
  obtain ⟨C0, hC0Impl⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, hcomapImpl⟩ := hCompInProof_15 δ hValueNonneg
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ hminImpl => ?_⟩
  have hM := maxCRelation_2 W
  have hLe_59 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have hSLeZ := maxIdentity_12 W
  have hWIdentity_3 := castRingHomIdentity_22 W
  set StdElimCondition := W.map (Int.castRingHom ℂ)
  set S := maxInProof_4 StdElimCondition
  have hS1 : 1 ≤ S := by rw [hSLeZ]; exact_mod_cast hLe_59.trans hM
  have hS0 : 0 < S := by linarith
  have hNormIdentity_20 : 1 ≤ ‖StdElimCondition.Δ‖ := by rw [hWIdentity_3]; exact_mod_cast hLe_59
  have hNormIdentity_28 : ‖StdElimCondition.Δ‖ ≤ S := by rw [hWIdentity_3, hSLeZ]; exact_mod_cast hM
  have hWeierstrassCurveIdentity : StdElimCondition.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hNormIdentity_20
    linarith
  set A := curveArea StdElimCondition
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have hA0Impl : 0 < A := lt_of_lt_of_le hp (finrankLog_3 StdElimCondition hWeierstrassCurveIdentity)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have hq1Impl : 1 ≤ S / ‖StdElimCondition.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq0Impl : 0 ≤ log (S / ‖StdElimCondition.Δ‖) := log_nonneg hq1Impl
  have hqs : log (S / ‖StdElimCondition.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le hNormIdentity_20)
  have hYMembership : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖StdElimCondition.Δ‖)) := hC0Impl StdElimCondition hWeierstrassCurveIdentity
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖StdElimCondition.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hLogLeAdd_3 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log hA0Impl hYMembership
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have hl1Impl := logBound_31 hValueNonneg (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by exact_mod_cast valuePos_64 W.c₄ W.Δ
  have hN : 0 < (corollariesInProof_3 W : ℝ) := by linarith
  set n := log (corollariesInProof_3 W : ℝ) with hn
  have hn0Impl : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := hcomapImpl W hΔ hminImpl
  have hlinImpl : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have infinitePlaceInProof_44 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg hn0Impl (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg hValueNonneg.le hn0Impl) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← hSLeZ, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end Corollaries
