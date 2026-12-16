module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open MeasureTheory Set
open scoped ENNReal

def toNNRealInProof_14 (m v u : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def valuationBound_32 (m v μ : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo 0 (μ / 2), toNNRealInProof_14 m v u

theorem toNNRealEqZero_6 {m v u : ℝ} (h : 1 - 2 * u - 4 * v / (m * u) ≤ 0) :
    toNNRealInProof_14 m v u = 0 := by
  unfold toNNRealInProof_14
  rw [max_eq_right h]
  simp

theorem valuationBoundBound_7 {m v v' : ℝ} (hm : 0 < m) (hvImpl : v ≤ v') (μ : ℝ) :
    valuationBound_32 m v' μ ≤ valuationBound_32 m v μ := by
  unfold valuationBound_32
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  unfold toNNRealInProof_14
  apply ENNReal.ofReal_le_ofReal
  have hu0 : 0 < u := hu.1
  have h1 : 4 * v / (m * u) ≤ 4 * v' / (m * u) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hm hu0).le
  have h2 : max (1 - 2 * u - 4 * v' / (m * u)) 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 :=
    max_le_max (by linarith) le_rfl
  have h3 : (max (1 - 2 * u - 4 * v' / (m * u)) 0) ^ 2 ≤ (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ 0) h2 2
  exact div_le_div_of_nonneg_right h3 hu0.le

theorem valuationBoundBound_11 (m v : ℝ) {μ μ' : ℝ} (hμ : μ ≤ μ') : valuationBound_32 m v μ ≤ valuationBound_32 m v μ' := by
  unfold valuationBound_32
  exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))

theorem valuationBoundEqZero {m v μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hvImpl : m * min μ 1 ≤ 8 * v) :
    valuationBound_32 m v μ = 0 := by
  unfold valuationBound_32
  have hminImpl : 0 < min μ 1 := lt_min hμ one_pos
  have hv0Impl : 0 < v := by
    have : 0 < m * min μ 1 := mul_pos hm hminImpl
    linarith
  have h0 : ∀ u ∈ Ioo (0 : ℝ) (μ / 2), toNNRealInProof_14 m v u = 0 := by
    intro u hu
    have hu0 : 0 < u := hu.1
    apply toNNRealEqZero_6
    by_cases hu2 : 1 / 2 ≤ u
    · have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
      linarith
    · push_neg at hu2
      have hubImpl : u < min μ 1 / 2 := by
        rw [lt_div_iff₀ two_pos]
        exact lt_min (by linarith [hu.2]) (by linarith)
      have hmul : m * u < m * (min μ 1 / 2) := mul_lt_mul_of_pos_left hubImpl hm
      have hring : m * (min μ 1 / 2) = m * min μ 1 / 2 := by ring
      have hle : m * u ≤ 4 * v := by linarith
      have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
      linarith
  have h1 : ∫⁻ u in Ioo 0 (μ / 2), toNNRealInProof_14 m v u ≤ ∫⁻ _u in Ioo 0 (μ / 2), (0 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioo fun u hu => (h0 u hu).le
  rw [lintegral_zero] at h1
  exact le_antisymm h1 (zero_le)

theorem valuationBoundLeENNReal {m v μ : ℝ} (hm : 0 < m) (hvImpl : 0 < v) (hμ : 0 < μ) :
    valuationBound_32 m v μ ≤ ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hv0Impl : v ≠ 0 := hvImpl.ne'
  set a := 4 * v / m with mvPowerSeriesSlice
  set b := min μ 1 / 2 with hcposInProof_3
  have ha : 0 < a := div_pos (by linarith) hm
  have hb : 0 < b := div_pos (lt_min hμ one_pos) two_pos
  rcases le_or_gt b a with hba | hab
  · have hle : m * min μ 1 ≤ 8 * v := by
      rw [hcposInProof_3, mvPowerSeriesSlice, div_le_div_iff₀ two_pos hm] at hba
      linarith
    rw [valuationBoundEqZero hm hμ hle]
    exact zero_le
  · have hptImpl : ∀ u ∈ Ioo (0 : ℝ) (μ / 2),
        toNNRealInProof_14 m v u ≤ (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u := by
      intro u hu
      have hu0 : 0 < u := hu.1
      by_cases hmem : u ∈ Ioo a b
      · rw [Set.indicator_apply, if_pos hmem]
        unfold toNNRealInProof_14
        apply ENNReal.ofReal_le_ofReal
        have hB : 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 := le_max_right _ _
        have hB1 : max (1 - 2 * u - 4 * v / (m * u)) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
        have hsq : (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right hsq hu0.le
      · rw [Set.indicator_apply, if_neg hmem]
        apply le_of_eq
        apply toNNRealEqZero_6
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with h | h
        · have hle : m * u ≤ 4 * v := by
            rw [mvPowerSeriesSlice, le_div_iff₀ hm] at h
            linarith
          have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
          linarith
        · have hu2 : 1 / 2 ≤ u := by
            rcases le_total μ 1 with h1 | h1
            · rw [hcposInProof_3, min_eq_left h1] at h
              linarith [hu.2]
            · rw [hcposInProof_3, min_eq_right h1] at h
              linarith
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
    have hint : IntegrableOn (fun u : ℝ => 1 / u) (Ioo a b) := by
      have hc : ContinuousOn (fun u : ℝ => 1 / u) (Icc a b) :=
        continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc valuationBound_32 m v μ
        ≤ ∫⁻ u in Ioo 0 (μ / 2), (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_mono' measurableSet_Ioo hptImpl
      _ ≤ ∫⁻ u, (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioo a b, ENNReal.ofReal (1 / u) := lintegral_indicator measurableSet_Ioo _
      _ = ENNReal.ofReal (∫ u in Ioo a b, 1 / u) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact (one_div_pos.mpr (ha.trans hu.1)).le
      _ = ENNReal.ofReal (Real.log (b / a)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
            integral_one_div_of_pos ha hb]
      _ = ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
          congr 2
          rw [mvPowerSeriesSlice, hcposInProof_3]
          field_simp
          ring

end ZeroFreeHalfPlane.DepTauCardDepData
