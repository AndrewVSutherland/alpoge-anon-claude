module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget
public import P.ArtinLFunctions.TestFunctionApproximation.MeasurableRange
public import P.ArtinLFunctions.TestFunctionApproximation.MulBound
public import P.ArtinLFunctions.TestFunctionApproximation.MaxMin
public import P.ArtinLFunctions.TestFunctionApproximation.MulLeIntegral
public import P.ArtinLFunctions.TestFunctionApproximation.ExpBound
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

theorem uLeEVariationOn {η β a Δ : ℝ} (hη : 0 < η) (hLe_63 : η ≤ β) (hMulBound_40 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (finsuppSingle_54 : ∀ k, 0 ≤ ψ k)
    (naturalInProof_69 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (expRangeFilter η β a Δ ψ) ∧
      (∀ u, 0 ≤ expRangeFilter η β a Δ ψ u ∧ expRangeFilter η β a Δ ψ u ≤ rangeInProof_16 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → expRangeFilter η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * rangeInProof_16 η β ψ ≤ expRangeFilter η β a Δ ψ u) ∧
      eVariationOn (expRangeFilter η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * rangeInProof_16 η β ψ) ∧
      rangeInProof_16 η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, expRangeFilter η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |expRangeFilter η β a Δ ψ u - (∫ v in a..a + Δ, expRangeFilter η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, expRangeFilter η β a Δ ψ v ∧
      ∑ s ∈ rangeFilter_9 η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := LeFloorFloorEqIffTheory.measurableRange hη hLe_63 hMulBound_40 hΔ ha finsuppSingle_54 naturalInProof_69
  have hlowImpl : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * rangeInProof_16 η β ψ ≤ expRangeFilter η β a Δ ψ u := fun u h1 h2 =>
    LeFloorFloorEqIffTheory.mulBoundInProof_204 hη hLe_63 hMulBound_40 hΔ ha finsuppSingle_54 naturalInProof_69 u h1 h2
  obtain ⟨m1, prodEqMul⟩ := LeFloorFloorEqIffTheory.mulLeIntegral_3 hη hLe_63 hMulBound_40 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) hlowImpl
  exact ⟨hm, hb, hsupp, hlowImpl, LeFloorFloorEqIffTheory.eVariationOnLeENNReal_4 hη hLe_63 hMulBound_40 hΔ ha finsuppSingle_54 naturalInProof_69, m1, prodEqMul,
    LeFloorFloorEqIffTheory.expBound_100 hη hLe_63 hMulBound_40 ha⟩

theorem integralBound_23 {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem polyLeRange {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (finsuppSingle_54 : ∀ k, 0 ≤ ψ k)
    (naturalInProof_69 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    polyInProof η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => finsuppSingle_54 k) _
  unfold polyInProof
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases hMulEqPos : ψ j = 0
    · rw [hMulEqPos]; exact hG
    have hAddEqNotLt : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => hMulEqPos (naturalInProof_69 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have hAddLeN : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => finsuppSingle_54 k) _) hAddLeN
  · exact hG

theorem mulLePoly {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (finsuppSingle_54 : ∀ k, 0 ≤ ψ k) (naturalInProof_69 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ rangeFilter_9 η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, polyInProof η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ polyInProof η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, polyInProof η ψ s u ≤ η * rangeInProof_16 η β ψ ∧
      ∫ u in (0 : ℝ)..T, polyInProof η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * rangeInProof_16 η β ψ) := by
  have hsupp : ∀ u, polyInProof η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold polyInProof at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have hAddEqNotLt : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (naturalInProof_69 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ polyInProof η ψ s u := fun u => by
    unfold polyInProof
    split_ifs
    · exact finsuppSingle_54 _
    · exact le_rfl
  have hcmImpl : Measurable (polyInProof η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have hEBound_2 : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have hLe_48 : Integrable G := integrable_finsetSum _ fun k _ => hEBound_2 k
  have hSubringIdentity_3 : ∫ u, G u = η * rangeInProof_16 η β ψ := by
    rw [integral_finsetSum _ fun k _ => hEBound_2 k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold rangeInProof_16
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := polyLeRange hη finsuppSingle_54 naturalInProof_69 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← hSubringIdentity_3]
    exact integralBound_23 hcmImpl.aestronglyMeasurable hLe_48 hnn hle T
  · rw [← hSubringIdentity_3, ← integral_const_mul]
    refine integralBound_23 (f := fun u => polyInProof η ψ s u * Real.exp (-u))
      (hcmImpl.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (hLe_48.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show polyInProof η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : polyInProof η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => finsuppSingle_54 k) _)
    calc polyInProof η ψ s u * Real.exp (-u) ≤ polyInProof η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * polyInProof η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end ArtinLSeries.IntervalIntegralEVariationOnTheory
