module

public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def icoIndicator_5 (g : TendstoFinsetSumCondition) (m i₀ kl hMap : ℕ) : FinSignTypeAttributeData m := fun i j μ =>
  ∑ i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap),
    if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendstoGtElimDistinct i').indicator 1 μ else 0

theorem icoIndicatorIdentity_3 (g : TendstoFinsetSumCondition) {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) :
    icoIndicator_2 g i₀ kl hMap α = icoIndicator_5 g m i₀ kl hMap α.2 := rfl

theorem existsIco (g : TendstoFinsetSumCondition) {a b : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η))) :
    ∃ i ∈ Finset.Ico a b, μ ∈ g.tendstoGtElimDistinct i := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hq : 0 < μ / g.β := div_pos hμ0 hβ
  set x := Real.log (μ / g.β) / g.η with hx
  have hMulEqLog_2 : x * g.η = Real.log (μ / g.β) := by rw [hx]; field_simp
  have hlo : (a : ℝ) < x := by
    have h3 : Real.exp (a * g.η) < μ / g.β := by
      rw [lt_div_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (a * g.η))]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp, ← hMulEqLog_2] at h4
    exact lt_of_mul_lt_mul_right h4 hη.le
  have hhi : x ≤ b := by
    have h3 : μ / g.β ≤ Real.exp (b * g.η) := by
      rw [div_le_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (b * g.η))]
    have h4 := Real.log_le_log hq h3
    rw [Real.log_exp, ← hMulEqLog_2] at h4
    exact le_of_mul_le_mul_right h4 hη
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg a) hlo
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hhi
    omega
  · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hl : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have hu : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
    rw [hcast]
    constructor
    · have h4 : ((⌈x⌉₊ : ℝ) - 1) * g.η < Real.log (μ / g.β) := by
        rw [← hMulEqLog_2]; exact mul_lt_mul_of_pos_right hl hη
      have h5 := Real.exp_lt_exp.mpr h4
      rw [Real.exp_log hq, lt_div_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp (((⌈x⌉₊ : ℝ) - 1) * g.η))]
    · have e : (⌈x⌉₊ : ℝ) - 1 + 1 = ⌈x⌉₊ := by ring
      rw [e]
      have h4 : Real.log (μ / g.β) ≤ (⌈x⌉₊ : ℝ) * g.η := by
        rw [← hMulEqLog_2]; exact mul_le_mul_of_nonneg_right hu hη.le
      have h5 := Real.exp_le_exp.mpr h4
      rw [Real.exp_log hq, div_le_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp ((⌈x⌉₊ : ℝ) * g.η))]

theorem iIdentity_20 (g : TendstoFinsetSumCondition) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') : i = i' := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1Impl, h2'⟩ := h'
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have k1Impl : Real.exp (i * g.η) < Real.exp ((i' + 1) * g.η) := by
    have := lt_of_lt_of_le h1 h2'
    exact lt_of_mul_lt_mul_left this hβ.le
  have k2Impl : Real.exp (i' * g.η) < Real.exp ((i + 1) * g.η) := by
    have := lt_of_lt_of_le h1Impl h2
    exact lt_of_mul_lt_mul_left this hβ.le
  rw [Real.exp_lt_exp] at k1Impl k2Impl
  have l1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right k1Impl hη.le
  have l2Impl : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right k2Impl hη.le
  have m1 : i < i' + 1 := by exact_mod_cast l1
  have prodEqMul : i' < i + 1 := by exact_mod_cast l2Impl
  omega

theorem oneLeIcoIndicator_3 (g : TendstoFinsetSumCondition) {m i₀ kl hMap i' : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hi' : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)) (hμ : μ ∈ g.tendstoGtElimDistinct i')
    (hc : (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) : 1 ≤ icoIndicator_5 g m i₀ kl hMap i j μ := by
  unfold icoIndicator_5
  have e : (if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendstoGtElimDistinct i').indicator 1 μ else 0 : ℝ≥0) = 1 := by
    rw [if_pos hc, Set.indicator_of_mem hμ, Pi.one_apply]
  refine le_of_eq_of_le e.symm ?_
  exact Finset.single_le_sum
    (f := fun i' => if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendstoGtElimDistinct i').indicator 1 μ else 0)
    (fun _ _ => zero_le) hi'

theorem oneLeIcoIndicator (g : TendstoFinsetSumCondition) {m i₀ kl hMap : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp ((i₀ : ℕ) * g.η)) (g.β * Real.exp (((i₀ + hMap : ℕ) : ℝ) * g.η)))
    (hij : (i : ℕ) + j < m) : 1 ≤ icoIndicator_5 g m i₀ kl hMap i j μ := by
  obtain ⟨i', hi', hμ'⟩ := existsIco g hμ
  rw [Finset.mem_Ico] at hi'
  exact oneLeIcoIndicator_3 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inl ⟨hi'.1, hij⟩)

theorem oneLeIcoIndicator_2 (g : TendstoFinsetSumCondition) {m i₀ kl hMap : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp ((i₀ : ℕ) * g.η)))
    (hj : j < m) : 1 ≤ icoIndicator_5 g m i₀ kl hMap i j μ := by
  obtain ⟨i', hi', hμ'⟩ := existsIco g hμ
  rw [Finset.mem_Ico] at hi'
  exact oneLeIcoIndicator_3 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inr ⟨hi'.2, hj⟩)

theorem icoIndicatorIdentity_2 (g : TendstoFinsetSumCondition) (m i₀ kl hMap : ℕ) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    icoIndicator_5 g m i₀ kl hMap i j μ = 0 ∨ icoIndicator_5 g m i₀ kl hMap i j μ = 1 := by
  unfold icoIndicator_5
  by_cases h : ∃ i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i'
  · obtain ⟨i', hi', hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i' hi' (fun b _ hb => by
      have hnot : μ ∉ g.tendstoGtElimDistinct b := fun arithmeticEffectiveForm_60 => hb (iIdentity_20 g arithmeticEffectiveForm_60 hμ)
      rw [Set.indicator_of_notMem hnot]
      split_ifs <;> rfl)]
    rw [Set.indicator_of_mem hμ, Pi.one_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    left
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Set.indicator_of_notMem (h b hb)]
    split_ifs <;> rfl

theorem icoIndicator_6 (g : TendstoFinsetSumCondition) {m n : ℕ} (hmn : m ≤ n) (i₀ kl hMap : ℕ) : MeasurableConditionCondition n (icoIndicator_5 g m i₀ kl hMap) := by
  intro i
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold icoIndicator_5
    refine Finset.measurable_sum _ fun i' _ => ?_
    split_ifs
    · exact measurable_one.indicator measurableSet_Ioc
    · exact measurable_const
  · rcases icoIndicatorIdentity_2 g m i₀ kl hMap i j μ with h | h <;> simp [h]
  · unfold icoIndicator_5
    refine Finset.sum_le_sum fun i' _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold icoIndicator_5
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [if_neg (by omega)]

end ArtinLSeries.Filter.IndicatorConeTheory
