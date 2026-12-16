module

public import P.ResidueConePoints.GaloisConjugateShifts.RangeInclusionCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FlatCondition.MeasurableCeilMeasurableFromTopTheory

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts

private theorem measurableOfApply (P : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (MatrixInProof.of_applyInProof P h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem matrixLeOne_3 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

private theorem integrableOnGtIoc {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem measurableSlice_2 {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem sliceLeOne {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem matrixZModToNNReal_3 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinLSeries_7 (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, matrixOfApply f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * ProjectiveLineCones.matrixZMod r i).toNNReal * matrixOfApply f 1 η β j μ := by
  simp only [artinLSeries_7, matrixZModToNNReal, matrixOfApply_2, matrixOfApply, Finset.sum_apply]

private theorem measurableInProof_36 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (artinLSeries_7 (n := n) f 1 η r 1 β i j) := by
  rw [show artinLSeries_7 (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, matrixOfApply f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * ProjectiveLineCones.matrixZMod r i).toNNReal * matrixOfApply f 1 η β j μ from
    funext (matrixZModToNNReal_3 f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => measurableOfApply _ _ _ _).add
    (Measurable.mul ?_ (measurableOfApply _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem expBound_198 {β₀ : ℝ} (hLe_68 : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem logPos_14 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : matrixOfApply f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold matrixOfApply MatrixInProof.of_applyInProof at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold MatrixInProof.matrixInProof_42 at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have hNeInProof : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((hIcoInclusion β.1).2 _ hNeInProof).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem rangeInclusionNNReal {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (rangeInclusion n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (coeffFinsupp_4 : μ ≤ 3 / 2) :
    (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [matrixZModToNNReal_3, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (matrixOfApply f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ cardCardUniv : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast matrixLeOne_3 _ _ _ _ _
      _ = n := by simp
  have h2 : (matrixOfApply f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast matrixLeOne_3 _ _ _ _ _
  have h3 : 0 ≤ (matrixOfApply f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : ProjectiveLineCones.matrixZMod (rangeInclusion n) i ≤ (rangeInclusion n : ℝ) / 2 := by
    unfold ProjectiveLineCones.matrixZMod
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have ht0Impl : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have ht1Impl : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (rangeInclusion n : ℝ) / 2 := by positivity
  have hc : max ((rangeInclusion n : ℝ) / 2 + (1 - 2 / 3 * μ) * ProjectiveLineCones.matrixZMod (rangeInclusion n) i) 0 ≤ rangeInclusion n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * ProjectiveLineCones.matrixZMod (rangeInclusion n) i ≤ (1 - 2 / 3 * μ) * ((rangeInclusion n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ ht0Impl
    nlinarith
  have hrrImpl : (rangeInclusion n : ℝ) = 50 * n := by unfold rangeInclusion; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem rangeInclusionMemRange {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t))
    (hn : 1 ≤ n) (hLe_68 : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (matrixOfApply f 1 η β j μ : ℝ) / 1) +
        (rangeInclusion n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (matrixOfApply f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0Impl : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact integrableOnGtIoc ha hb _ _
  have hbIImpl : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (matrixOfApply f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (measurableOfApply _ _ _ _) fun μ => matrixLeOne_3 _ _ _ _ _
  have hsIImpl : ∀ (i : Fin (rangeInclusion n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (measurableSlice_2 (measurableInProof_36 f η _ β i j) α) fun μ => sliceLeOne _ _ _ _
  have hsupp : ∀ j' μ, matrixOfApply f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := logPos_14 f hIcoInclusion hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (logPos_14 f hIcoInclusion hη β j' μ h0).1] at this
    linarith [expBound_198 hLe_68]
  have hptImpl : Set.EqOn
      (fun μ => ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) * ((matrixOfApply f 1 η β j μ : ℝ) / 1) +
        (rangeInclusion n + 1) * ∑ k' : Fin n, (matrixOfApply f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have coeffFinsupp_4 : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact expBound_198 hLe_68)
    simp only [div_one]
    have hK : ∀ i : Fin (rangeInclusion n + 1), (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (rangeInclusionNNReal f η β i j hμ1 coeffFinsupp_4).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => rangeEqMul_7 hn0Impl _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (rangeInclusion n + 1), (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (rangeInclusion n + 1), ((rangeInclusion n - i : ℕ) : ℝ)) * (matrixOfApply f 1 η β j μ : ℝ) +
          (rangeInclusion n + 1) * ∑ k' : Fin n, (matrixOfApply f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, matrixOfApply_7 f (rangeInclusion n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [artinLSeries, artinLSeries_2, matrixOfApply_2, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [matrixOfApply]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (rangeInclusion n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (artinLSeries_7 (n := n) f 1 η (rangeInclusion n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => hsIImpl i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => hsIImpl i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hptImpl]
  clear e1 hptImpl hsIImpl hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((hbIImpl β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => hbIImpl _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => hbIImpl _]

theorem sumIdentity_334 {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end ArtinLSeries.GaloisConjugateShifts.FlatCondition.MeasurableCeilMeasurableFromTopTheory
