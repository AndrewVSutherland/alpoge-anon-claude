module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem ioiLeMax {f : ℝ → ℝ} {lo hi c : ℝ} (hlo : 0 < lo)
    (h0 : ∀ μ, 0 < μ → 0 ≤ f μ) (hf : ∀ μ, 0 < μ → f μ ≤ (Set.Icc lo hi).indicator (fun _ => c) μ) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ c * max (hi - lo) 0 := by
  have hint : Integrable ((Set.Icc lo hi).indicator (fun _ : ℝ => c)) (volume.restrict (Set.Ioi 0)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((continuous_const.integrableOn_Icc (μ := volume)).mono subset_rfl Measure.restrict_le_self)
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun _ => c) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => h0 μ hμ) hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => hf μ hμ)
    _ = c * max (hi - lo) 0 := by
        rw [setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_right.2 (show Set.Icc lo hi ⊆ Set.Ioi 0 from fun μ hμ => lt_of_lt_of_le hlo hμ.1), setIntegral_const, Real.volume_real_Icc,
          smul_eq_mul, mul_comm]

theorem ioiLeOne (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hHiLeMul : hi ≤ 19 / 10 * lo) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 := by
  have h := ioiLeMax (f := fun μ => (a μ : ℝ) * a μ / μ) (lo := lo) (hi := hi) (c := 1 / lo) hlo
    (fun μ hμ => div_nonneg (by positivity) hμ.le) (fun μ hμ => by
      by_cases ha : a μ = 0
      · rw [ha]
        simp only [NNReal.coe_zero, zero_mul, zero_div]
        exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hlo).le) _
      · obtain ⟨h1, h2⟩ := hsupp μ ha
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨h1, h2⟩)]
        have ha1Impl : (a μ : ℝ) ≤ 1 := by exact_mod_cast hle μ
        have ha0 : (0 : ℝ) ≤ a μ := (a μ).2
        calc (a μ : ℝ) * a μ / μ ≤ 1 / μ := by
              rw [div_le_div_iff_of_pos_right hμ]
              nlinarith
          _ ≤ 1 / lo := one_div_le_one_div_of_le hlo h1)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 / lo * max (hi - lo) 0 := h
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hlo]
      exact max_le (by linarith) hlo.le

theorem ioiLeHi (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ hi := by
  have h := ioiLeMax (f := fun μ => (a μ : ℝ)) (lo := lo) (hi := hi) (c := 1) hlo
    (fun μ _ => (a μ).2) (fun μ _ => by
      by_cases ha : a μ = 0
      · rw [ha, NNReal.coe_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hsupp μ ha)]
        exact_mod_cast hle μ)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ 1 * max (hi - lo) 0 := h
    _ ≤ hi := by
      rw [one_mul]
      exact max_le (by linarith) hhi

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem cardNonneg_5 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hHiLeMul : hi ≤ 19 / 10 * lo) (hle : ∀ α j μ, st α j μ ≤ 1) :
    0 ≤ rangeIoi_4 n st ∧ rangeIoi_4 n st ≤ Fintype.card σ * n := by
  unfold rangeIoi_4 rangeIoi
  constructor
  · exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ =>
      setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (by positivity) (le_of_lt hμ)
  · calc ∑ α, ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ) * st α m μ / μ
        ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ =>
            ioiLeOne (st α m) hlo (hsupp α m) hHiLeMul (hle α m)
      _ = Fintype.card σ * n := by simp

theorem cardBound_115 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ α j μ, st α j μ ≤ 1) :
    -(Fintype.card σ * n * hi) ≤ rangeIoi_10 e n st := by
  unfold rangeIoi_10
  have hD0 : ∀ α, 0 ≤ rangeIoi_8 n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ _ => (st α m μ).2
  have hD1 : ∀ α, rangeIoi_8 n (st α) ≤ n * hi := fun α => by
    unfold rangeIoi_8
    calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ)
        ≤ ∑ _m ∈ Finset.range n, hi :=
          Finset.sum_le_sum fun m _ => ioiLeHi (st α m) hlo hhi (hsupp α m) (hle α m)
      _ = n * hi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (by omega : Fintype.card Pl ≤ Fintype.card σ)
  have hAddBound_20 : 0 ≤ (n : ℝ) * hi := mul_nonneg n.cast_nonneg hhi
  have hsum : ∑ hMap_292 : Pl, -((n : ℝ) * hi) = -(Fintype.card Pl * ((n : ℝ) * hi)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc -(Fintype.card σ * n * hi) ≤ ∑ hMap_292 : Pl, -((n : ℝ) * hi) := by
        rw [hsum]
        nlinarith [mul_le_mul_of_nonneg_right hcard hAddBound_20]
    _ ≤ ∑ π, (rangeIoi_8 n (st (e.up π)) - rangeIoi_8 n (st (e.lo π))) :=
        Finset.sum_le_sum fun π _ => by linarith [hD0 (e.up π), hD1 (e.lo π)]

theorem rangeIoiEqAdd (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    0 ≤ rangeIoi_13 e n st ∧ 0 ≤ rangeIoiInr_2 e n st ∧ ∑ α, rangeIoi_2 n (st α) = rangeIoi_13 e n st + rangeIoiInr_2 e n st := by
  have hM : ∀ α, 0 ≤ rangeIoi_2 n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (st α m μ).2 (le_of_lt hμ)
  refine ⟨Finset.sum_nonneg fun π _ => hM _,
    add_nonneg (Finset.sum_nonneg fun π _ => hM _) (Finset.sum_nonneg fun i _ => hM _), ?_⟩
  unfold rangeIoi_13 rangeIoiInr_2 InjectiveElimCondition.up InjectiveElimCondition.lo
  rw [← e.sum_comp (fun α => rangeIoi_2 n (st α)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  ring

theorem rangeIoiEq_2 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) (h0 : ∀ α j μ, st α j μ = 0) :
    rangeIoi_4 n st = 0 ∧ rangeIoi_10 e n st = 0 ∧ rangeIoi_13 e n st = 0 ∧ rangeIoiInr_2 e n st = 0 := by
  simp [rangeIoi_4, rangeIoi, rangeIoi_10, rangeIoi_8, rangeIoi_13, rangeIoiInr_2, rangeIoi_2, h0]

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

