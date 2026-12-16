module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

public section

noncomputable section

namespace Corollaries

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

private theorem rangeFilterEqZero (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ m : ℤ, (p : ℤ) ^ k ∣ f.eval m) : rangeFilter_18 f k p = 0 := by
  have hcountImpl : rootCountMod f (p ^ k) = p ^ k := by
    unfold rootCountMod
    rw [filter_true_of_mem fun m _ => by rw [Nat.cast_pow]; exact h _, card_range]
  have hNeInProof : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  unfold rangeFilter_18
  rw [hcountImpl, Nat.cast_pow, div_self hNeInProof, sub_self]

private theorem rangeFilterPos_2 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : 0 < rangeFilter_18 f k p := by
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
  have hlt : rootCountMod f (p ^ k) < p ^ k := by
    unfold rootCountMod
    refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg hr0]; exact hPrimeNatAbs
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  unfold rangeFilter_18
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast hlt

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

theorem rangeFilterProdNonneg : CorollariesUpdateConditionCondition_4 := by
  intro hB hR f hf k hk
  have hnn : ∀ z, 0 ≤ rangeFilter_25 f k z := fun z =>
    prod_nonneg fun p hp => rangeFilterNonneg f k (mem_filter.1 hp).2
  have hbdd : BddBelow (Set.range (rangeFilter_25 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hnn z
  rw [rangeFilterIdentity_7]
  constructor
  · intro hpos p hp
    by_contra hallImpl
    push Not at hallImpl
    have hzeroImpl : rangeFilter_25 f k p = 0 :=
      prod_eq_zero (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
        (rangeFilterEqZero f k hp hallImpl)
    have hle := ciInf_le hbdd p
    linarith
  · intro hallImpl
    obtain ⟨u, v, D, hD, hUV⟩ := hB ℤ ℚ f (by rwa [algebraMap_int_eq])
    set r := f.natDegree
    set N := D.natAbs + 4 * r + 4 with hN
    have hRangeFilter : ∀ p ∈ ((range (N + 1)).filter Nat.Prime), 0 < rangeFilter_18 f k p :=
      fun p hp => rangeFilterPos_2 f k (mem_filter.1 hp).2 (hallImpl p (mem_filter.1 hp).2)
    have hA : 0 < rangeFilter_25 f k N := prod_pos hRangeFilter
    have hbound : ∀ z, rangeFilter_25 f k N / 2 ≤ rangeFilter_25 f k z := by
      intro z
      refine le_trans ?_ (rangeFilterBound_2 f k (le_max_left z N))
      set w := max z N with hw
      set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
      have complexInProof_7 : N ≤ w := le_max_right z N
      have hsplit : rangeFilter_25 f k w =
          rangeFilter_25 f k N * ∏ p ∈ T, rangeFilter_18 f k p := by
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
            have hLogBound : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by
              have : 4 * r ≤ N + 1 := by omega
              exact_mod_cast this
            rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
            linarith
      have hprodImpl : 1 / 2 ≤ ∏ p ∈ T, rangeFilter_18 f k p := by
        have := sumLeProd T
          (fun p => (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)
          (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).1)
          (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).2)
        unfold rangeFilter_18
        linarith
      rw [hsplit]
      nlinarith
    exact lt_of_lt_of_le (half_pos hA) (le_ciInf hbound)

end Corollaries
