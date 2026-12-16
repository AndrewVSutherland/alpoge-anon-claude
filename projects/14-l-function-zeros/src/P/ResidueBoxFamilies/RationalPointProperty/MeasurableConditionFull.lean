module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseCeilLtAddOneTheory.OneSubInvLeLogOfPosMeasurableSumTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.RampProfiles

theorem iIdentity_22 {g : TendstoFinsetSumCondition} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') : i = i' := by
  simp only [ZeroFreeHalfPlane.TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at h h'
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.hValuePos_2.le)) g.hValuePos.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.hValuePos_2.le)) g.hValuePos.le
    linarith [h.1, h'.2]

theorem fullIdentity_2 {g : TendstoFinsetSumCondition} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (j : ℕ) :
    FullImpl.rangeIndicator_2 g f j μ = if j < f i then 1 else 0 := by
  simp only [FullImpl.rangeIndicator_2]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.tendstoGtElimDistinct b := fun hb' => hb (iIdentity_22 hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem fullEqZero_2 {g : TendstoFinsetSumCondition} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) (j : ℕ) :
    FullImpl.rangeIndicator_2 g f j μ = 0 := by
  simp only [FullImpl.rangeIndicator_2]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem measurableConditionFull {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ hMap : ℕ)
    (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) :
    ZeroFreeHalfPlane.MeasurableCondition n (FullImpl.rangeIndicator_2 (expMulPos h η hh hη existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) ∧
      (expMulPos h η hh hη existsCongr i₀ hMap).LamCondition (FullImpl.rangeIndicator_2 (expMulPos h η hh hη existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) ∧
      (∀ j μ, (FullImpl.rangeIndicator_2 (expMulPos h η hh hη existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (FullImpl.rangeIndicator_2 (expMulPos h η hh hη existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) j μ ≠ 0 → (expMulPos h η hh hη existsCongr i₀ hMap).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (FullImpl.rangeIndicator_2 (expMulPos h η hh hη existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (expMulPos h η hh hη existsCongr i₀ hMap).K, μ ∈ (expMulPos h η hh hη existsCongr i₀ hMap).tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      rw [fullIdentity_2 _ hi hValuePos_29]
      split_ifs <;> simp
    · push_neg at hμ
      rw [fullEqZero_2 _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => fullEqZero_2 _ hμ j⟩, hle, fun j μ hNeInProof => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (expMulPos h η hh hη existsCongr i₀ hMap).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [ZeroFreeHalfPlane.TendstoFinsetSumCondition.tendstoGtElimDistinct]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (expMulPos h η hh hη existsCongr i₀ hMap).K, μ ∈ (expMulPos h η hh hη existsCongr i₀ hMap).tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      rw [fullIdentity_2 _ hi hValuePos_29, fullIdentity_2 _ hi hValuePos_29]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [fullEqZero_2 _ hμ, fullEqZero_2 _ hμ]
  · funext μ
    simp only [FullImpl.rangeIndicator_2, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [fullIdentity_2 _ hi hμ, fullIdentity_2 _ hi hμ']
  · by_cases hμ : ∃ i < (expMulPos h η hh hη existsCongr i₀ hMap).K, μ ∈ (expMulPos h η hh hη existsCongr i₀ hMap).tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      simp only [ZeroFreeHalfPlane.TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hValuePos_29
      have hβ := (expMulPos h η hh hη existsCongr i₀ hMap).hValuePos
      have hValueNonneg_21 : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp hValueNonneg_21)) hValuePos_29.1
      · have hILeK : ((i : ℝ) + 1) ≤ ((i₀ + hMap : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp  ((i + 1) * η) ≤
            (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp (((i₀  + hMap : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hILeK hη.le)) hβ.le
        have h2 : (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp  (((i₀ + hMap : ℕ) : ℝ) * η) = h * Real.exp (hMap * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + hMap : ℕ) : ℝ) * η) = h * Real.exp (hMap * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have hLogEqCeilLtAddOne_4 : (hMap : ℝ) < Real.log 2 / η + 1 := by
          rw [hLogIdentity_7]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have hLogEqBy_69 : (hMap : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_4 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have hLogEqBy_221 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have hLogIdentity_5 : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (hMap : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (hMap * η) < 3 := by
          calc Real.exp (hMap * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (hMap * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (expMulPos h η hh hη existsCongr i₀ hMap).β * Real.exp ((i + 1) * η) := hValuePos_29.2
        linarith
    · push_neg at hμ
      exact absurd (fullEqZero_2 _ hμ j) hNeInProof

end ArtinLSeries.Base.BaseCeilLtAddOneTheory.OneSubInvLeLogOfPosMeasurableSumTheory
