module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

namespace Corollaries

private theorem unfoldNatAbsLe {x x' k k' : ℤ} (hx : x ∣ x') (hk : k ∣ k') (hk' : k' ≠ 0) :
    natAbsPrimeFactors x k ≤ natAbsPrimeFactors x' k' := by
  unfold natAbsPrimeFactors
  calc ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x then p ^ 2 else p)
      ≤ ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod fun p _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (h1.trans hx) h2
        · exact Nat.le_self_pow two_ne_zero p
        · exact le_rfl
    _ ≤ ∏ p ∈ k'.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod_of_subset_of_one_le
          (Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hk) (Int.natAbs_ne_zero.mpr hk'))
          fun p hp _ => ?_
        have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        split_ifs
        · exact h1.trans (Nat.le_self_pow two_ne_zero p)
        · exact h1

private theorem mulBoundInProof_170 {x a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    natAbsPrimeFactors x (a * b) ≤ natAbsPrimeFactors x a * natAbsPrimeFactors x b := by
  unfold natAbsPrimeFactors
  rw [Int.natAbs_mul,
    Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  have h1 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  split_ifs
  · positivity
  · exact h1

private theorem natAbsPrimeFactorsLe (x : ℤ) : natAbsPrimeFactors x 1728 ≤ 36 := by
  have h : (1728 : ℤ).natAbs.primeFactors = {2, 3} := by
    rw [show (1728 : ℤ).natAbs = 2 ^ 6 * 3 ^ 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  unfold natAbsPrimeFactors
  rw [h, Finset.prod_pair (by norm_num)]
  split_ifs <;> norm_num

public theorem onePosFindGreatest : CorollariesCondition_19 := by
  intro ε K hε hLtInProof_11 hK evalEqNatDegree findGreatestInProof W hΔ hminImpl
  classical
  let P : ℕ → Prop := fun u => 0 < u ∧ (u : ℤ) ^ 4 ∣ W.c₄ ∧ (u : ℤ) ^ 6 ∣ W.c₆
  have hP1 : P 1 := ⟨one_pos, by simp, by simp⟩
  have hAsIdealIff : P (Nat.findGreatest P 6) := Nat.findGreatest_spec (by norm_num) hP1
  have hmax : ∀ v, P v → v ≤ Nat.findGreatest P 6 := fun v hvImpl =>
    Nat.le_findGreatest (evalEqNatDegree W hΔ hminImpl v hvImpl.1 hvImpl.2.1 hvImpl.2.2) hvImpl
  have hUBound_2 : Nat.findGreatest P 6 ≤ 6 := Nat.findGreatest_le 6
  generalize Nat.findGreatest P 6 = u at hAsIdealIff hmax hUBound_2
  obtain ⟨hu0, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hAsIdealIff
  have hk : 1728 * W.Δ = (u : ℤ) ^ 12 * (x ^ 3 - y ^ 2) := by
    rw [W.c_relation, hx, hy]; ring
  have hk0Impl : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hΔ (by omega)
  have hxy : x ^ 3 ≠ y ^ 2 := fun h => hk0Impl (by rw [h, sub_self])
  have hred : IsScalingMinimal x y := by
    rintro p hp ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hle := hmax (p * u) ⟨Nat.mul_pos hp.pos hu0,
      ⟨a, by rw [hx, ha]; push_cast; ring⟩, ⟨b, by rw [hy, hb]; push_cast; ring⟩⟩
    have := hp.two_le
    nlinarith
  have h1728 : (1728 : ℤ) ≠ 0 := by norm_num
  have hcondImpl : natAbsPrimeFactors x (x ^ 3 - y ^ 2) ≤ 36 * corollariesInProof_3 W :=
    calc natAbsPrimeFactors x (x ^ 3 - y ^ 2) ≤ natAbsPrimeFactors W.c₄ (1728 * W.Δ) :=
          unfoldNatAbsLe ⟨(u : ℤ) ^ 4, by rw [hx]; ring⟩ ⟨(u : ℤ) ^ 12, by rw [hk]; ring⟩
            (mul_ne_zero h1728 hΔ)
      _ ≤ natAbsPrimeFactors W.c₄ 1728 * natAbsPrimeFactors W.c₄ W.Δ := mulBoundInProof_170 h1728 hΔ
      _ ≤ 36 * corollariesInProof_3 W := Nat.mul_le_mul_right _ (natAbsPrimeFactorsLe _)
  have hL : max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) =
      (u : ℤ) ^ 12 * max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := by
    have e1 : |W.c₄| ^ 3 = (u : ℤ) ^ 12 * |x| ^ 3 := by
      rw [hx, abs_mul, abs_pow, Nat.abs_cast]; ring
    have e2 : W.c₆ ^ 2 = (u : ℤ) ^ 12 * y ^ 2 := by rw [hy]; ring
    have e3Impl : 1728 * |W.Δ| = (u : ℤ) ^ 12 * |x ^ 3 - y ^ 2| := by
      rw [show (1728 : ℤ) * |W.Δ| = |1728 * W.Δ| by rw [abs_mul]; norm_num, hk, abs_mul,
        abs_pow, Nat.abs_cast]
    rw [e1, e2, e3Impl, ← mul_max_of_nonneg _ _ (by positivity),
      ← mul_max_of_nonneg _ _ (by positivity)]
  have hH := findGreatestInProof x y hxy hred
  rw [hL, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  set M : ℤ := max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2|
  have hM0Impl : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_max_of_le_right (abs_nonneg _) : (0 : ℤ) ≤ M)
  have ha : 0 < (1 - 5 * ε) / 6 := by linarith
  have hPowBound_130 : K * (natAbsPrimeFactors x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε) ≤
      K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcondImpl)
      (by linarith)) (by linarith)
  have hMb : (M : ℝ) ≤ (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) :=
    calc (M : ℝ) = ((M : ℝ) ^ ((1 - 5 * ε) / 6)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          (Real.rpow_rpow_inv hM0Impl ha.ne').symm
      _ ≤ (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM0Impl _) (hH.trans hPowBound_130) (inv_nonneg.mpr ha.le)
      _ = (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by rw [inv_div]
  have hPowIdentity_55 : (u : ℝ) ^ 12 ≤ 6 ^ 12 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hUBound_2) 12
  exact mul_le_mul hPowIdentity_55 hMb hM0Impl (by positivity)

end Corollaries
