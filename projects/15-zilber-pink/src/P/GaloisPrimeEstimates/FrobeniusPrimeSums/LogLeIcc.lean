module

public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

open Real

theorem logbBound_4 {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ ≤ r ∧ r < 2 * (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ := by
  have ht : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two hr
  have hr0 : 0 < r := by linarith
  have e : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb two_pos (by norm_num) hr0
  constructor
  · calc (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ = (2 : ℝ) ^ (⌊Real.logb 2 r⌋₊ : ℝ) :=
          (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 r :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le ht)
      _ = r := e
  · calc r = (2 : ℝ) ^ Real.logb 2 r := e.symm
      _ < (2 : ℝ) ^ ((⌊Real.logb 2 r⌋₊ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_floor_add_one _)
      _ = 2 * (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ := by
          rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast, mul_comm]

open scoped Classical in
theorem powLeLogb_4 (P : Set ℕ) {x₀ X c : ℝ} (hx₀ : 1 ≤ x₀) (hX : x₀ ≤ X)
    (hc : c ≤ ∑ q ∈ Finset.Icc ⌈x₀⌉₊ ⌊X⌋₊ with q ∈ P, (1 : ℝ) / q) :
    ∃ j ≤ ⌊Real.logb 2 (X / x₀)⌋₊, (2 : ℝ) ^ j * x₀ ≤ X ∧
      c / (⌊Real.logb 2 (X / x₀)⌋₊ + 1) ≤
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P, (1 : ℝ) / q := by
  set J := ⌊Real.logb 2 (X / x₀)⌋₊ with hJImpl
  have hNeZeroOfMemUnitSphereDistinct : 0 < x₀ := by linarith
  set S := (Finset.Icc ⌈x₀⌉₊ ⌊X⌋₊).filter (· ∈ P) with hS
  set castGt : ℕ → ℕ := fun q => ⌊Real.logb 2 (q / x₀)⌋₊ with castGt_2
  have hmem : ∀ q ∈ S, x₀ ≤ q ∧ (q : ℝ) ≤ X := fun q hq => by
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨Nat.ceil_le.mp hq.1.1, (Nat.le_floor_iff (by linarith)).mp hq.1.2⟩
  have hmaps : ∀ q ∈ S, castGt q ∈ Finset.range (J + 1) := fun q hq => by
    rw [Finset.mem_range, Nat.lt_succ_iff, castGt_2, hJImpl]
    refine Nat.floor_le_floor (Real.logb_le_logb_of_le one_lt_two ?_ ?_)
    · exact div_pos (by linarith [(hmem q hq).1]) hNeZeroOfMemUnitSphereDistinct
    · exact div_le_div_of_nonneg_right (hmem q hq).2 hNeZeroOfMemUnitSphereDistinct.le
  have hSLeUniv := Finset.sum_fiberwise_of_maps_to hmaps (fun q => (1 : ℝ) / q)
  have hSumEqZero : ∀ j ∈ Finset.range (J + 1),
      ∑ q ∈ S with castGt q = j, (1 : ℝ) / q ≤
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P,
          (1 : ℝ) / q := by
    intro j _
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => by positivity)
    rw [Finset.mem_filter] at hq
    obtain ⟨hqS, hqjImpl⟩ := hq
    have hq1Impl := hmem q hqS
    have hr : 1 ≤ (q : ℝ) / x₀ := (one_le_div hNeZeroOfMemUnitSphereDistinct).mpr hq1Impl.1
    obtain ⟨hlo, hhi⟩ := logbBound_4 hr
    have hCastNeZeroDistinct_4 : ⌊Real.logb 2 ((q : ℝ) / x₀)⌋₊ = j := hqjImpl
    rw [hCastNeZeroDistinct_4] at hlo hhi
    rw [le_div_iff₀ hNeZeroOfMemUnitSphereDistinct] at hlo
    rw [div_lt_iff₀ hNeZeroOfMemUnitSphereDistinct] at hhi
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [hS, Finset.mem_filter] at hqS
    refine ⟨⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩, hqS.2⟩
  have hNeInProof : (Finset.range (J + 1)).Nonempty := Finset.nonempty_range_add_one
  have hle : ∑ _j ∈ Finset.range (J + 1), c / ((J : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (J + 1),
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P,
          (1 : ℝ) / q := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((J + 1 : ℕ) : ℝ) * (c / ((J : ℝ) + 1)) = c := by
      push_cast
      field_simp
    rw [this]
    calc c ≤ ∑ q ∈ S, (1 : ℝ) / q := hc
      _ = _ := hSLeUniv.symm
      _ ≤ _ := Finset.sum_le_sum hSumEqZero
  obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le hNeInProof hle
  have hjJImpl : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨j, hjJImpl, ?_, hjle⟩
  have hr : 1 ≤ X / x₀ := (one_le_div hNeZeroOfMemUnitSphereDistinct).mpr hX
  have h2 := (logbBound_4 hr).1
  rw [← hJImpl, le_div_iff₀ hNeZeroOfMemUnitSphereDistinct] at h2
  calc (2 : ℝ) ^ j * x₀ ≤ (2 : ℝ) ^ J * x₀ := by
        gcongr
        exact one_le_two
    _ ≤ X := h2

open scoped Classical in
theorem logLeIcc (P : Set ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ P, (1 : ℝ) / q ≤
      ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ P, Real.log q := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  have hPowBound_79 : Y ≤ q := Nat.ceil_le.mp hq.1.1
  have hq0Impl : 0 < (q : ℝ) := by linarith
  have hLLeY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlq : Real.log Y ≤ Real.log q := Real.log_le_log (by linarith) hPowBound_79
  rw [mul_one_div, div_le_iff₀ hq0Impl]
  nlinarith

end ZeroFreeHalfPlane
