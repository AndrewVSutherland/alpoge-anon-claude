module
public import P.GaloisPrimeEstimates.DepthMeasures.ValuationBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < valuationBound_32 m v μ}).toReal

def eNNRealOfReal_8 (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < valuationBound_32 m v μ}

theorem valuationBoundEqZero_4 (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : valuationBound_32 m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [valuationBound_32, Set.Ioo_eq_empty_of_le h]

theorem emptyIdentity_11 {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : eNNRealOfReal_8 m c μ = ∅ := by
  ext v
  simp [eNNRealOfReal_8, valuationBoundEqZero_4 m v hμ]

theorem iooInclusion_2 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    eNNRealOfReal_8 m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨hv0Impl, hlt⟩
  refine ⟨hv0Impl, ?_⟩
  by_contra hgeImpl
  push_neg at hgeImpl
  have h8Impl : m * min μ 1 ≤ 8 * v := by linarith
  rw [valuationBoundEqZero hm hμ h8Impl] at hlt
  simp at hlt

theorem volumeLeENNReal_3 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (eNNRealOfReal_8 m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (eNNRealOfReal_8 m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (iooInclusion_2 hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem volumeNeTop_3 {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (eNNRealOfReal_8 m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [emptyIdentity_11 c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volumeLeENNReal_3 hm h)

theorem depthLeMin {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (eNNRealOfReal_8 m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volumeLeENNReal_3 hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem monotoneDepth {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (eNNRealOfReal_8 m c μ)).toReal ≤ (volume (eNNRealOfReal_8 m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [emptyIdentity_11 c h0]
    simp
  · refine ENNReal.toReal_mono (volumeNeTop_3 hm c μ') (measure_mono ?_)
    rintro v ⟨hvImpl, hlt⟩
    exact ⟨hvImpl, lt_of_lt_of_le hlt (valuationBoundBound_11 m v h)⟩

theorem antitoneGtDepth {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (eNNRealOfReal_8 m c' μ)).toReal ≤ (volume (eNNRealOfReal_8 m c μ)).toReal
  refine ENNReal.toReal_mono (volumeNeTop_3 hm c μ) (measure_mono ?_)
  rintro v ⟨hvImpl, hlt⟩
  exact ⟨hvImpl, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem eNNRealLtValuationBound {m c μ v : ℝ} (hm : 0 < m) (hvImpl : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < valuationBound_32 m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : eNNRealOfReal_8 m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((valuationBoundBound_7 hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (eNNRealOfReal_8 m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hvImpl.le]
  linarith

theorem vLeDepth {m c μ v : ℝ} (hm : 0 < m) (hvImpl : 0 < v)
    (h : ENNReal.ofReal c < valuationBound_32 m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ eNNRealOfReal_8 m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (valuationBoundBound_7 hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hvImpl.le]
    _ ≤ (volume (eNNRealOfReal_8 m c μ)).toReal :=
        ENNReal.toReal_mono (volumeNeTop_3 hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end ZeroFreeHalfPlane.DepTauCardDepData
