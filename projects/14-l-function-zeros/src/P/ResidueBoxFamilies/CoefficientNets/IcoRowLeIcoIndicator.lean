module
public import P.ResidueBoxFamilies.CoefficientNets.FamMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {g : TendstoFinsetSumCondition} {i₀ kl hMap m : ℕ}

private theorem iEqJ_2 {g : TendstoFinsetSumCondition} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → False := by
    intro a b hab ha hb
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.hValuePos.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sumIdentity_640 {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.tendstoGtElimDistinct i')
    (hz : ∀ i, μ ∉ g.tendstoGtElimDistinct i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (iEqJ_2 hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((iEqJ_2 hm hμ) ▸ hi)

private theorem icoRowEqIco {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.tendstoGtElimDistinct i') :
    icoRow_2 g i₀ kl hMap k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold icoRow_2
  rw [sumIdentity_640 hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem icoRowEqZero {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.tendstoGtElimDistinct i) :
    icoRow_2 g i₀ kl hMap k row j μ = 0 := by
  unfold icoRow_2
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem icoRowIdentity_3 (k row j : ℕ) (μ : ℝ) :
    icoRow_2 g i₀ kl hMap k row j μ = 0 ∨ icoRow_2 g i₀ kl hMap k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.tendstoGtElimDistinct i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [icoRowEqIco hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (icoRowEqZero hμ)

private theorem icoRowLeOne (k row j : ℕ) (μ : ℝ) : icoRow_2 g i₀ kl hMap k row j μ ≤ 1 := by
  rcases icoRowIdentity_3 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem icoRowBound_2 {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    icoRow_2 g i₀ kl hMap k row j μ ≤ icoRow_2 g i₀ kl hMap k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.tendstoGtElimDistinct i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [icoRowEqIco hi', icoRowEqIco hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [icoRowEqZero hμ]
    exact zero_le

private theorem icoRowIdentity_4 {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (hμ' : μ' ∈ g.tendstoGtElimDistinct i) :
    icoRow_2 g i₀ kl hMap k row j μ = icoRow_2 g i₀ kl hMap k row j μ' := by
  rw [icoRowEqIco hμ, icoRowEqIco hμ']

private theorem measurableIcoRow_2 (k row j : ℕ) : Measurable (icoRow_2 g i₀ kl hMap k row j) := by
  unfold icoRow_2
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem oneStrictBound_57 (m k : ℕ) : artinLSeries_30 m k < 1 := by
  unfold artinLSeries_30
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem addEqOne_28 (m k : ℕ) : artinLSeries_30 m k + (1 - artinLSeries_30 m k) = 1 :=
  add_tsub_cancel_of_le (oneStrictBound_57 m k).le

private theorem unfoldGcongrLe_6 {m k k' : ℕ} (hk : k ≤ k') : artinLSeries_30 m k' ≤ artinLSeries_30 m k := by
  unfold artinLSeries_30
  gcongr

private theorem icoRowEqRow (d row j : ℕ) (μ : ℝ) : icoRow g i₀ kl hMap m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ icoRow g i₀ kl hMap m d row j μ = 1 then
      artinLSeries_30 m (m - (d + 1)) + (1 - artinLSeries_30 m (m - (d + 1))) * icoRow_2 g i₀ kl hMap (m - (d + 1)) row j μ
    else icoRow g i₀ kl hMap m d row j μ := rfl

private theorem icoRowBound_3 (d row j : ℕ) (μ : ℝ) :
    icoRow g i₀ kl hMap m d row j μ ≤ icoRow_2 g i₀ kl hMap m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [icoRowEqRow]
    split_ifs with h
    · calc _ ≤ artinLSeries_30 m (m - (d + 1)) + (1 - artinLSeries_30 m (m - (d + 1))) * 1 := by
            gcongr; exact icoRowLeOne _ _ _ _
        _ = 1 := by rw [mul_one]; exact addEqOne_28 _ _
        _ = icoRow g i₀ kl hMap m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem icoRowLeOne_2 (d row j : ℕ) (μ : ℝ) : icoRow g i₀ kl hMap m d row j μ ≤ 1 :=
  (icoRowBound_3 d row j μ).trans (icoRowLeOne _ _ _ _)

private theorem icoRowIdentity_5 (d row j : ℕ) (μ : ℝ) :
    icoRow g i₀ kl hMap m d row j μ = 1 ∨ icoRow g i₀ kl hMap m d row j μ ≤ artinLSeries_30 m (m - d) := by
  induction d with
  | zero =>
    show icoRow_2 g i₀ kl hMap m row j μ = 1 ∨ icoRow_2 g i₀ kl hMap m row j μ ≤ artinLSeries_30 m (m - 0)
    rcases icoRowIdentity_3 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [icoRowEqRow]
    split_ifs with h
    · rcases icoRowIdentity_3 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact addEqOne_28 _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (unfoldGcongrLe_6 (by omega)))

private theorem icoRowEqOne (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : icoRow_2 g i₀ kl hMap k' row j μ = 1) : icoRow g i₀ kl hMap m d row j μ = 1 := by
  induction d with
  | zero =>
    show icoRow_2 g i₀ kl hMap m row j μ = 1
    exact le_antisymm (icoRowLeOne _ _ _ _) (h ▸ icoRowBound_2 (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [icoRowEqRow]
    split_ifs with hc
    · have hs : icoRow_2 g i₀ kl hMap (m - (d + 1)) row j μ = 1 :=
        le_antisymm (icoRowLeOne _ _ _ _) (h ▸ icoRowBound_2 hk' le_rfl μ)
      rw [hs, mul_one]; exact addEqOne_28 _ _
    · exact ht

private theorem icoRowBound (d row j : ℕ) (μ : ℝ) :
    icoRow g i₀ kl hMap m d row (j + 1) μ ≤ icoRow g i₀ kl hMap m d row j μ := by
  induction d with
  | zero => exact icoRowBound_2 le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [icoRowEqRow, icoRowEqRow]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : icoRow g i₀ kl hMap m d row j μ = 1
      · by_cases h2 : icoRow g i₀ kl hMap m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact icoRowBound_2 le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases icoRowIdentity_5 d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((unfoldGcongrLe_6 (by omega)).trans le_self_add)
      · have h2 : ¬ icoRow g i₀ kl hMap m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (icoRowLeOne_2 _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurableIcoRow (d row j : ℕ) : Measurable (icoRow g i₀ kl hMap m d row j) := by
  induction d with
  | zero => exact measurableIcoRow_2 _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ icoRow g i₀ kl hMap m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : icoRow g i₀ kl hMap m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ icoRow g i₀ kl hMap m d row j μ = 1 then
          artinLSeries_30 m (m - (d + 1)) + (1 - artinLSeries_30 m (m - (d + 1))) * icoRow_2 g i₀ kl hMap (m - (d + 1)) row j μ
        else icoRow g i₀ kl hMap m d row j μ := funext fun μ => icoRowEqRow d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (measurableIcoRow_2 _ _ _))) ih

private theorem icoRowIdentity_6 (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i)
    (hμ' : μ' ∈ g.tendstoGtElimDistinct i) : icoRow g i₀ kl hMap m d row j μ = icoRow g i₀ kl hMap m d row j μ' := by
  induction d with
  | zero => exact icoRowIdentity_4 hμ hμ'
  | succ d ih => rw [icoRowEqRow, icoRowEqRow, ih, icoRowIdentity_4 hμ hμ']

private theorem icoRowEqRow_2 {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)) (hh : i₀ ≤ i') :
    icoRow_2 g i₀ kl hMap k row j μ = if row + j < k then 1 else 0 := by
  rw [icoRowEqIco hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem icoRowEqRow_3 {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    icoRow g i₀ kl hMap m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then artinLSeries_30 m (row + j) else 1 := by
  induction d with
  | zero =>
    show icoRow_2 g i₀ kl hMap m row j μ = _
    rw [icoRowEqRow_2 hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [icoRowEqRow, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : artinLSeries_30 m (row + j) ≠ 1 := (oneStrictBound_57 _ _).ne
        have h1Impl : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, h1Impl, if_false, if_true, hl, and_false]
      · have h1Impl : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [icoRowEqRow_2 hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, addEqOne_28, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem measurableConditionEqIcoRow (hK : i₀ + hMap ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    ZeroFreeHalfPlane.MeasurableCondition n (icoRow_2 g i₀ kl hMap k row) ∧ g.LamCondition (icoRow_2 g i₀ kl hMap k row) ∧
      ∀ j μ, icoRow_2 g i₀ kl hMap k row j μ = 0 ∨ icoRow_2 g i₀ kl hMap k row j μ = 1 := by
  refine ⟨⟨fun j => measurableIcoRow_2 k row j, ⟨1, fun j μ => icoRowLeOne k row j μ⟩,
    fun j μ => icoRowBound_2 le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => icoRowIdentity_4 hμ hμ', fun j μ hμ => ?_⟩, fun j μ => icoRowIdentity_3 k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.tendstoGtElimDistinct i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [icoRowEqIco hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact icoRowEqZero hμ
  · unfold icoRow_2
    refine Finset.sum_eq_zero fun i hi => ?_
    have hILeK : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i hILeK]

theorem measurableConditionLeIcoRow (hK : i₀ + hMap ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    ZeroFreeHalfPlane.MeasurableCondition n (icoRow g i₀ kl hMap m d row) ∧ g.LamCondition (icoRow g i₀ kl hMap m d row) ∧
      ∀ j μ, icoRow g i₀ kl hMap m d row j μ ≤ icoRow_2 g i₀ kl hMap m row j μ := by
  have hs := measurableConditionEqIcoRow (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurableIcoRow d row j, ⟨1, fun j μ => icoRowLeOne_2 d row j μ⟩,
    fun j μ => icoRowBound d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => icoRowIdentity_6 d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => icoRowBound_3 d row j μ⟩
  · exact le_antisymm ((icoRowBound_3 d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((icoRowBound_3 d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem rowIdentity_8 {k d row : ℕ} (factorialInProof_2 : k + (d + 1) = m) (mulLeAdd : row ≤ k) :
    icoRow g i₀ kl hMap m d row = rowInProof_4 m k (icoRow g i₀ kl hMap m d) row + (1 - artinLSeries_30 m k) • oneGt_2 (icoRow g i₀ kl hMap m d) row ∧
    icoRow g i₀ kl hMap m (d + 1) row =
      rowInProof_4 m k (icoRow g i₀ kl hMap m d) row + (1 - artinLSeries_30 m k) • icoRow_2 g i₀ kl hMap k row ∧
    (∀ j μ, icoRow_2 g i₀ kl hMap k row j μ ≤ oneGt_2 (icoRow g i₀ kl hMap m d) row j μ) ∧
    (∀ j μ, rowInProof_4 m k (icoRow g i₀ kl hMap m d) row j μ ≤ artinLSeries_30 m k) ∧
    (∀ j μ, oneGt_2 (icoRow g i₀ kl hMap m d) row j μ ≠ 0 → rowInProof_4 m k (icoRow g i₀ kl hMap m d) row j μ = artinLSeries_30 m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, icoRow_2 g i₀ kl hMap k row j μ = 1 → icoRow g i₀ kl hMap m d row j μ = 1 :=
    fun j μ h => icoRowEqOne d row j μ (by omega) h
  have hJImpl : ∀ j μ, icoRow g i₀ kl hMap m d row j μ ≠ 1 → icoRow g i₀ kl hMap m d row j μ ≤ artinLSeries_30 m k :=
    fun j μ h => ((icoRowIdentity_5 d row j μ).resolve_left h).trans (unfoldGcongrLe_6 (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowInProof_4, oneGt_2]
    by_cases ht : icoRow g i₀ kl hMap m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, addEqOne_28]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [icoRowEqRow, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowInProof_4]
    by_cases ht : icoRow g i₀ kl hMap m d row j μ = 1
    · rw [if_pos ⟨mulLeAdd, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases icoRowIdentity_3 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold oneGt_2
    rcases icoRowIdentity_3 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold rowInProof_4
    split_ifs with ht
    exacts [le_rfl, hJImpl j μ ht]
  · unfold oneGt_2 at h
    unfold rowInProof_4
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem icoRowIdentity_2 {k d row : ℕ} (factorialInProof_2 : k + (d + 1) = m) (mulLeAdd : k < row) :
    icoRow g i₀ kl hMap m (d + 1) row = icoRow g i₀ kl hMap m d row := by
  funext j μ
  rw [icoRowEqRow, if_neg (fun h => absurd h.1 (by omega))]

theorem icoRowLeIcoIndicator {κ : ℕ} (α : matrixInProof_2 κ m) (j : ℕ) (μ : ℝ) :
    icoRow g i₀ kl hMap m m α.2 j μ ≤ icoIndicator_3 g i₀ kl hMap α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.tendstoGtElimDistinct i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold icoIndicator_3
    rw [sumIdentity_640 hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, icoRowEqRow_3 hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold artinLSeries_30
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (icoRowBound_3 _ _ _ _).trans ?_
        rw [icoRowEqIco hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (icoRowBound_3 _ _ _ _).trans (le_of_eq ?_)
      rw [icoRowEqIco hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (icoRowBound_3 _ _ _ _).trans (le_of_eq (icoRowEqZero hμ)) |>.trans (zero_le)

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
