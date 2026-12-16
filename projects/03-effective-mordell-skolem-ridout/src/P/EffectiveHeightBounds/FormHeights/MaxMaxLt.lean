module
public import P.EffectiveHeightBounds.FormHeights.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open AbcStatement Corollaries Filter

private lemma naturalRadicalPos_3 (a : ℕ) : 0 < naturalRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadicalLeA_3 {a : ℕ} (ha : 0 < a) : naturalRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma naturalRadicalBound_11 (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (naturalRadicalPos_3 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (naturalRadicalPos_3 a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma naturalRadicalLeA_2 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical (a ^ k) ≤ a := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow a hk]
  exact naturalRadicalLeA_3 ha

private def arithmeticRoth_102 (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma arithmeticRothEqOne (m : ℕ) : arithmeticRoth_102 m 0 = 1 := rfl
private lemma arithmeticRothEqPow_2 (m : ℕ) : arithmeticRoth_102 m 1 = (m : ℤ) ^ 3 := rfl
private lemma arithmeticRothEqAdd (m : ℕ) : arithmeticRoth_102 m 2 = 3 * m * (m + 1) := rfl
private lemma arithmeticRothEqPow (m : ℕ) : arithmeticRoth_102 m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma sumEqZero_53 (m : ℕ) : ∑ i, arithmeticRoth_102 m i = 0 := by
  rw [Fin.sum_univ_four, arithmeticRothEqOne, arithmeticRothEqPow_2, arithmeticRothEqAdd, arithmeticRothEqPow]
  ring

private lemma univEqOne_7 (m : ℕ) : Finset.univ.gcd (arithmeticRoth_102 m) = 1 := by
  have h : Finset.univ.gcd (arithmeticRoth_102 m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := arithmeticRoth_102 m) (Finset.mem_univ 0)
    rwa [arithmeticRothEqOne] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma valuePos_232 {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < arithmeticRoth_102 m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, arithmeticRothEqOne]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, arithmeticRothEqPow_2]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, arithmeticRothEqAdd]; positivity
  · exact absurd rfl hi

private lemma sumPos_6 {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, arithmeticRoth_102 m i :=
  Finset.sum_pos (fun i hi => valuePos_232 hm i (fun h => h3 (h ▸ hi))) ht

private lemma corollariesUnivCondition {m : ℕ} (hm : 1 ≤ m) :
    Corollaries.NoVanishingSubsum (arithmeticRoth_102 m) := by
  intro s hs hsuImpl
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hsuImpl ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := sumPos_6 hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have haddImpl := Finset.sum_compl_add_sum s (arithmeticRoth_102 m)
    rw [sumEqZero_53] at haddImpl
    intro h0
    rw [h0] at haddImpl
    linarith
  · exact (sumPos_6 hm s hs h3).ne'

private lemma natAbsEqPow (m : ℕ) :
    (∏ j, arithmeticRoth_102 m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, arithmeticRoth_102 m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, arithmeticRothEqOne, arithmeticRothEqPow_2, arithmeticRothEqAdd, arithmeticRothEqPow]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma naturalRadicalLePow_5 {k : ℕ} (hk : 1 ≤ k) :
    naturalRadical (∏ j, arithmeticRoth_102 (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : naturalRadical ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact naturalRadicalLeA_2 (by norm_num) (by positivity)
  rw [natAbsEqPow]
  calc naturalRadical (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ naturalRadical (3 * (4 ^ k - 1) ^ 4) * naturalRadical ((4 ^ k - 1 + 1) ^ 4) := naturalRadicalBound_11 _ _
    _ ≤ (naturalRadical 3 * naturalRadical ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (naturalRadicalBound_11 _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (naturalRadicalLeA_3 (by norm_num))
          (naturalRadicalLeA_2 hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem maxMaxLt : CorollariesCondition_264 := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have hTendstoEqBy : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, hk1Impl, hbig⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp hTendstoEqBy).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at hbig
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have hradImpl := naturalRadicalLePow_5 hk1Impl
  have h := hN (arithmeticRoth_102 (4 ^ k - 1)) (sumEqZero_53 _) (univEqOne_7 _)
    (corollariesUnivCondition hm1) 1
  rw [arithmeticRothEqPow_2] at h
  set m := 4 ^ k - 1
  set R : ℝ := (naturalRadical (∏ j, arithmeticRoth_102 m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (naturalRadicalPos_3 _)
  have hDimEqAdd : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast hradImpl
  have hcomapImpl : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) hDimEqAdd (le_max_right _ _)
  have e3Impl : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have e4 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have e5 : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := e5.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := e4
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [e3Impl]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end Arithmetic.Roth.Subspace
