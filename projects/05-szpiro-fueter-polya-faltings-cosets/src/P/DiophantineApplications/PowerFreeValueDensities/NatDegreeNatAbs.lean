module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private def rangeFilter_18 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def rangeFilter_25 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, rangeFilter_18 f k p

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

private theorem rangeFilterNonneg_3 (f : ℤ[X]) (k z : ℕ) :
    0 ≤ rangeFilter_25 f k z ∧ rangeFilter_25 f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => rangeFilterNonneg f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => rangeFilterNonneg f k (mem_filter.1 hp).2)
      fun _ hp => rangeFilterLeOne_3 f k (mem_filter.1 hp).2⟩

private theorem rangeFilterBound_2 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    rangeFilter_25 f k w ≤ rangeFilter_25 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold rangeFilter_25
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact rangeFilterNonneg f k (mem_filter.1 hp).2
  · exact rangeFilterNonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact rangeFilterLeOne_3 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem iocLeSub (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n hznImpl ih =>
    rw [sum_Ioc_succ_top hznImpl]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans hznImpl
    have hstepImpl : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem iocBound_13 (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := iocLeSub z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem natDegreeNatAbs : CorollariesUpdateConditionCondition_24 := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, hDle, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have hNatDegreeIdentity_24 : D.natAbs ≤ corollariesUpdateCondition_3 d H := by
    rw [Int.abs_eq_natAbs] at hDle
    exact_mod_cast hDle
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have hz1Impl : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1Impl
  have hDistStrictBound : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ rangeFilter_25 f k z - ⨅ w : ℕ, rangeFilter_25 f k w ∧
    rangeFilter_25 f k z - ⨅ w : ℕ, rangeFilter_25 f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (rangeFilter_25 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (rangeFilterNonneg_3 f k w).1
  have hlowImpl : ∀ w, rangeFilter_25 f k z - (d : ℝ) / z ≤ rangeFilter_25 f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := rangeFilterBound_2 f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : rangeFilter_25 f k w =
        rangeFilter_25 f k z * ∏ p ∈ T, rangeFilter_18 f k p := by
      unfold rangeFilter_25
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have hPrimeIdentity_2 : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have infinitePlaceInProof_41 : ∀ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := hPrimeIdentity_2 p hp
      have hpD : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact powBoundInProof_414 f hk hpp (hR f u v D p k hpp (by omega) hUV hpD)
    have hsum : ∑ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum infinitePlaceInProof_41
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := hPrimeIdentity_2 p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (iocBound_13 z hz1Impl w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have hprodImpl : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, rangeFilter_18 f k p := by
      have := sumLeProd T
        (fun p => (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).1)
        (fun p hp => (powNonneg_5 f k (hPrimeIdentity_2 p hp).1).2)
      unfold rangeFilter_18
      linarith
    obtain ⟨hP0, hP1⟩ := rangeFilterNonneg_3 f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hprodImpl hP0
    have h2 : rangeFilter_25 f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left hDistStrictBound hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf hlowImpl
  linarith

end Corollaries.PowerFreeValues
