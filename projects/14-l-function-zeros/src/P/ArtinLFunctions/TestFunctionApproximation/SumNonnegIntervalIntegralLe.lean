module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory.MeasurableSetUIccIsCompactUIccTheory

open MeasureTheory

variable {G : Type*}

theorem measurablePoly (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (polyInProof η ψ s) := by
  unfold polyInProof
  exact Measurable.ite measurableSet_Ici
    (measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.sub_const _).div_const _)))
    measurable_const

theorem polyRange (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (B : ℝ) {u : ℝ} (hu : u ≤ B) :
    |polyInProof η ψ s u| ≤ ∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |ψ k| := by
  unfold polyInProof
  split_ifs with h
  · refine Finset.single_le_sum (f := fun k => |ψ k|) (fun k _ => abs_nonneg _) ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff]
    refine Nat.floor_le_floor ?_
    rcases lt_trichotomy η 0 with hη | hη | hη
    · have h1 : (u - s * η) / η ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨by linarith, hη.le⟩)
      exact h1.trans (by positivity)
    · simp [hη]
    · rw [abs_of_pos hη]
      exact (div_le_div_of_nonneg_right (by linarith) hη.le).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hη.le)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem polyNonneg {η : ℝ} {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (s : ℕ) (u : ℝ) :
    0 ≤ polyInProof η ψ s u := by
  unfold polyInProof
  split_ifs
  · exact hψ _
  · exact le_rfl

theorem measurableInProof_26 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (mvPowerSeriesConstantCoeff_5 : G) (n s : ℕ) (τ : G) :
    Measurable (polyInProof_14 η φ mvPowerSeriesConstantCoeff_5 n s τ) := by
  by_cases h : mvPowerSeriesConstantCoeff_5 = τ
  · have e : polyInProof_14 η φ mvPowerSeriesConstantCoeff_5 n s τ = polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ n) s := by
      funext u; simp [polyInProof_14, h]
    rw [e]; exact measurablePoly _ _ _
  · have e : polyInProof_14 η φ mvPowerSeriesConstantCoeff_5 n s τ = fun _ => 0 := by
      funext u; simp [polyInProof_14, h]
    rw [e]; exact measurable_const

theorem existsRangeIteTrue (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (mvPowerSeriesConstantCoeff_5 : G) (n s : ℕ) (τ : G) (B : ℝ) :
    ∃ C : ℝ, ∀ u ≤ B, |polyInProof_14 η φ mvPowerSeriesConstantCoeff_5 n s τ u| ≤ C := by
  refine ⟨∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |φ τ ⌊(s : ℝ) * η⌋₊ n k|, fun u hu => ?_⟩
  by_cases h : mvPowerSeriesConstantCoeff_5 = τ
  · simp only [polyInProof_14, h, ite_true]
    exact polyRange _ _ _ _ hu
  · simp only [polyInProof_14, h, ite_false, abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem boundedDegreeMembership_6 {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∃ C : ℝ, ∀ u ≤ B, |h i u| ≤ C) : ∃ C : ℝ, ∀ u ≤ B, |∑ i ∈ s, h i u| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C1, hcomapImpl⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨C2Impl, submoduleMatrix_8⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨C1 + C2Impl, fun u hu => ?_⟩
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (hcomapImpl u hu) (submoduleMatrix_8 u hu))

theorem intervalIntegrableVolume {f : ℝ → ℝ} (hf : Measurable f) {T C : ℝ}
    (hC : ∀ u ∈ Set.uIcc 0 T, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := C) isCompact_uIcc.measure_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact hC u hu

theorem uBound_3 {T u : ℝ} (hu : u ∈ Set.uIcc 0 T) : u ≤ |T| ∧ -u ≤ |T| := by
  rcases Set.mem_uIcc.mp hu with h | h
  · exact ⟨h.2.trans (le_abs_self T), by linarith [abs_nonneg T]⟩
  · exact ⟨h.2.trans (abs_nonneg T), by linarith [neg_abs_le T]⟩

theorem intervalIntegrableGtExp {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T C D d : ℝ} (hd : 0 ≤ d) (hC : ∀ u ≤ |T|, |f u| ≤ C) (hD : ∀ u ≤ |T|, |g u| ≤ D) :
    IntervalIntegrable (fun u => f (u - d) * g u * Real.exp (-u)) volume 0 T := by
  refine intervalIntegrableVolume (C := C * D * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := uBound_3 hu
  rw [abs_mul, abs_mul, Real.abs_exp]
  have h1 := hC (u - d) (by linarith [hu'.1])
  have h2 := hD u hu'.1
  have h3 : Real.exp (-u) ≤ Real.exp |T| := Real.exp_le_exp.mpr hu'.2
  have hC0Impl : 0 ≤ C := (abs_nonneg _).trans h1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hC0Impl) h3 (Real.exp_pos _).le (mul_nonneg hC0Impl hD0)

theorem intervalIntegrableGtExp_3 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) :
    IntervalIntegrable (fun u => f u * Real.exp (-u)) volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  refine intervalIntegrableVolume (C := C * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := uBound_3 hu
  rw [abs_mul, Real.abs_exp]
  have h1 := hC u hu'.1
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hu'.2) (Real.exp_pos _).le ((abs_nonneg _).trans h1)

theorem intervalIntegrableVolume_6 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  exact intervalIntegrableVolume hf fun u hu => hC u (uBound_3 hu).1

variable [Fintype G]

theorem sumIdentity_99 {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    rexpInProof T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, rexpInProof T (Y i) := by
  unfold rexpInProof
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi => intervalIntegrableGtExp_3 (hm i hi τ) (hb i hi τ)

theorem eNNRealIdentity_2 {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    eNNRealLeMetric T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, eNNRealLeMetric T (Y i) := by
  unfold eNNRealLeMetric
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_finsetSum fun i hi => intervalIntegrableVolume_6 (hm i hi τ) (hb i hi τ)

theorem mulIdentity_281 (T c : ℝ) (Y : G → ℝ → ℝ) :
    rexpInProof T (fun τ u => c * Y τ u) = c * rexpInProof T Y := by
  unfold rexpInProof
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem mulIdentity_92 (T c : ℝ) (Y : G → ℝ → ℝ) :
    eNNRealLeMetric T (fun τ u => c * Y τ u) = c * eNNRealLeMetric T Y := by
  unfold eNNRealLeMetric
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_const_mul _ _

theorem sumNonnegIntervalIntegralLe (T : ℝ) (Y : G → ℝ → ℝ) (hY : ∀ τ u, 0 ≤ Y τ u) :
    0 ≤ rexpInProof T Y * eNNRealLeMetric T Y ∧ (0 ≤ T → 0 ≤ rexpInProof T Y ∧ 0 ≤ eNNRealLeMetric T Y) ∧
      (T ≤ 0 → rexpInProof T Y ≤ 0 ∧ eNNRealLeMetric T Y ≤ 0) := by
  have hpos : 0 ≤ T → 0 ≤ rexpInProof T Y ∧ 0 ≤ eNNRealLeMetric T Y := fun hT =>
    ⟨Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
        mul_nonneg (hY τ u) (Real.exp_pos _).le,
      Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => hY τ u⟩
  have hneg : T ≤ 0 → rexpInProof T Y ≤ 0 ∧ eNNRealLeMetric T Y ≤ 0 := fun hT => by
    refine ⟨Finset.sum_nonpos fun τ _ => ?_, Finset.sum_nonpos fun τ _ => ?_⟩
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => mul_nonneg (hY τ u) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => hY τ u
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 T with hT | hT
  · exact mul_nonneg (hpos hT).1 (hpos hT).2
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hT).1 (hneg hT).2

end ArtinLSeries.IntervalIntegralEVariationOnTheory.MeasurableSetUIccIsCompactUIccTheory
