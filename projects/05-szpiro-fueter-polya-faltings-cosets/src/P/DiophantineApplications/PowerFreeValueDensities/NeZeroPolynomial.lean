module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private def rangeFilter_18 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def rangeFilter_25 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, rangeFilter_18 f k p

private theorem rangeFilterIdentity_7 (f : ℤ[X]) (k : ℕ) :
    powerFreeDensity f k = ⨅ z : ℕ, rangeFilter_25 f k z := rfl

private theorem qBound_7 (f : ℤ[X]) (q : ℕ) : rootCountMod f q ≤ q := by
  unfold rootCountMod
  exact (card_filter_le _ _).trans (card_range q).le

private theorem powNonneg_5 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := qBound_7 f (p ^ k)
  exact_mod_cast this

private theorem rangeFilterNonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ rangeFilter_18 f k p :=
  sub_nonneg.2 (powNonneg_5 f k hp).2

private theorem rangeFilterLeOne_3 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    rangeFilter_18 f k p ≤ 1 :=
  sub_le_self _ (powNonneg_5 f k hp).1

private theorem powStrictBound_51 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : rootCountMod f (p ^ k) < p ^ k := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with rangePolynomial_2
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have hPrimeNatAbs : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [rangePolynomial_2, Nat.cast_pow] at h3; exact h3)
  unfold rootCountMod
  refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
  · rw [mem_range]; omega
  · rw [Int.toNat_of_nonneg hr0]; exact hPrimeNatAbs

private theorem powLeRangeFilter_2 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : ((p : ℝ) ^ k)⁻¹ ≤ rangeFilter_18 f k p := by
  have hlt := powStrictBound_51 f k hp h
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hle : (rootCountMod f (p ^ k) : ℝ) + 1 ≤ (p : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  unfold rangeFilter_18
  rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  linarith

private theorem powBoundInProof_414 (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : rootCountMod f (p ^ k) ≤ r) :
    (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem sumLeProd (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have ha1Impl := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 ha1Impl), mul_nonneg ha0 hs0]

private theorem rangeFilterBound_2 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    rangeFilter_25 f k w ≤ rangeFilter_25 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold rangeFilter_25
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact rangeFilterNonneg f k (mem_filter.1 hp).2
  · exact rangeFilterNonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact rangeFilterLeOne_3 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem powLeRangeFilter (f : ℤ[X]) (k N : ℕ)
    (hallImpl : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) :
    ((4 : ℝ) ^ (k * N))⁻¹ ≤ rangeFilter_25 f k N := by
  have hprim : ((primorial N : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ (k * N) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast primorial_le_four_pow N
  have hIntermediateFieldEqBy_5 : (0 : ℝ) < ((primorial N : ℕ) : ℝ) ^ k := by
    have := primorial_pos N
    positivity
  calc ((4 : ℝ) ^ (k * N))⁻¹ ≤ (((primorial N : ℕ) : ℝ) ^ k)⁻¹ := inv_anti₀ hIntermediateFieldEqBy_5 hprim
    _ = ∏ p ∈ (range (N + 1)).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹ := by
      rw [primorial, Nat.cast_prod, ← prod_pow, prod_inv_distrib]
    _ ≤ rangeFilter_25 f k N :=
      prod_le_prod₀ (fun p _ => by positivity)
        fun p hp => powLeRangeFilter_2 f k (mem_filter.1 hp).2
          (hallImpl p (mem_filter.1 hp).2)

private theorem oneLeH_2 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) : 1 ≤ H := by
  have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
    Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have h2 := h1.trans (hH f.natDegree)
  exact_mod_cast h2

private theorem addBound_595 (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 2 * d + 1 ≤ corollariesUpdateCondition_3 d H := by
  unfold corollariesUpdateCondition_3
  have h1 : 2 * d + 1 ≤ (2 * d + 1) * ((d + 1) * H) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos d) hH)
  exact h1.trans (Nat.le_self_pow (by omega) _)

theorem neZeroPolynomial_2 : CorollariesUpdateConditionCondition_22 := by
  intro hB hR f hf H hH k hk hallImpl
  obtain ⟨u, v, D, hD, hDle, hUV⟩ := hB f hf H hH
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  have expInProof_149 : 1 ≤ H := oneLeH_2 rEqZero hH
  set r := f.natDegree
  set N := corollariesUpdateCondition_9 r H with hN
  have hrootsInProof_8 := addBound_595 r expInProof_149
  have hDiscrIdentity : D.natAbs ≤ corollariesUpdateCondition_3 r H := by
    rw [Int.abs_eq_natAbs] at hDle
    exact_mod_cast hDle
  have hDN : D.natAbs < N := by
    rw [hN]; unfold corollariesUpdateCondition_9; omega
  have hrN : 4 * r ≤ N + 1 := by
    rw [hN]; unfold corollariesUpdateCondition_9; omega
  have hA := powLeRangeFilter f k N hallImpl
  have hbound : ∀ z, rangeFilter_25 f k N / 2 ≤ rangeFilter_25 f k z := by
    intro z
    refine le_trans ?_ (rangeFilterBound_2 f k (le_max_left z N))
    set w := max z N with hw
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
    have hsplit : rangeFilter_25 f k w =
        rangeFilter_25 f k N * ∏ p ∈ T, rangeFilter_18 f k p := by
      have complexInProof_7 : N ≤ w := le_max_right z N
      unfold rangeFilter_25
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ N)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, coprimeCard⟩; exact ⟨by omega, hp⟩
      · rintro ⟨coprimeCard, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have hPrimeIdentity_2 : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, hp.1.1⟩
    have infinitePlaceInProof_41 : ∀ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        r * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, coprimeCard, _⟩ := hPrimeIdentity_2 p hp
      have hpD : ¬ (p : ℤ) ∣ D := by
        intro hd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
        omega
      exact powBoundInProof_414 f hk hpp (hR f u v D p k hpp (by omega) hUV hpD)
    have hsum : ∑ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
      calc ∑ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum infinitePlaceInProof_41
        _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := hPrimeIdentity_2 p hp
          exact mem_Ioo.2 ⟨h1, h2⟩
        _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
        _ ≤ 1 / 2 := by
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hLogBound : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
          rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
          linarith
    have hprodImpl : 1 / 2 ≤ ∏ p ∈ T, rangeFilter_18 f k p := by
      have := sumLeProd T
        (fun p => (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).1)
        (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).2)
      unfold rangeFilter_18
      linarith
    have hA0Impl : 0 ≤ rangeFilter_25 f k N :=
      prod_nonneg fun p hp => rangeFilterNonneg f k (mem_filter.1 hp).2
    rw [hsplit]
    nlinarith
  rw [rangeFilterIdentity_7]
  refine le_ciInf fun z => ?_
  have heq : corollariesUpdateCondition_13 r H k = ((4 : ℝ) ^ (k * N))⁻¹ / 2 := by
    unfold corollariesUpdateCondition_13
    rw [← hN]
    ring
  rw [heq]
  linarith [hbound z]

end Corollaries.PowerFreeValues
