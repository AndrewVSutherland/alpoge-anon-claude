module

public import P.ResidueConePoints.ProjectiveLinePoints.MvPolynomialDvdAeval

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem expBound_39 (g : TendstoFinsetSumCondition) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.hValuePos_2.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.hValuePos.le

theorem disjointInProof_11 (g : TendstoFinsetSumCondition) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := expBound_39 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := expBound_39 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem ofApplyIdentity_4 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (m : ℕ) :
    s.of_applyInProof m μ = if m < s.f i then s.φ i else 0 := by
  unfold DepTauCardDepData.of_applyInProof
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ hNeInProof
    have hn : μ ∉ g.tendstoGtElimDistinct i' := fun h' => Set.disjoint_left.1 (disjointInProof_11 g hNeInProof) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem ofApplyEqZero {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) (m : ℕ) :
    s.of_applyInProof m μ = 0 := by
  unfold DepTauCardDepData.of_applyInProof
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem ofApplyLeOne_2 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) (m : ℕ) (μ : ℝ) : s.of_applyInProof m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [ofApplyIdentity_4 s hi hμ]
    split_ifs
    · exact s.hOneBound_4 i
    · exact zero_le_one
  · push_neg at h
    rw [ofApplyEqZero s h]
    exact zero_le_one

theorem measurableConditionOfApply_4 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : MeasurableCondition n s.of_applyInProof := by
  refine ⟨fun m => ?_, ⟨1, ofApplyLeOne_2 s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold DepTauCardDepData.of_applyInProof
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [DepTauCardDepData.of_applyInProof, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem ofApply_3 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) : g.LamCondition s.of_applyInProof := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ofApplyEqZero s hμ m⟩
  rw [ofApplyIdentity_4 s hi hμ, ofApplyIdentity_4 s hi hμ']

theorem leRflAbsurdLe {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem addBound_117 {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem quantitativeInProof_9 (h : NeZeroMeasurableConditionCondition) : PrimesCardCondition := by
  obtain ⟨c, hc⟩ := mvPolynomialDvdAeval h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L hinImpl hout hL N _ carrierInProof_13 carrierInProof_14 _ _ _ _ X T₀ T₁ cardInProof_129 cardInProof_131
    hNormLeExp AlgebraicNumbersImpl _ U hU hU₀ hU₁ hQb hE hN hN' u u' hIdealGtElim hu hu' V₀ V₀' locInl algebraicNumbersHN hp hp' x x' hx hx'
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hDepPos_3 : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [hinImpl i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have hLoLeHi_2 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    expBound_39 g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := expBound_39 g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have e3Impl : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have infinitePlaceInProof_41 : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have hinterImpl : ∀ m μ, (S (some (.inr j))).of_applyInProof m μ ≤ (S none).of_applyInProof m μ ∧
      (S none).of_applyInProof (m + 1) μ ≤ (S (some (.inr j))).of_applyInProof m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      have key : ∀ (s : DepTauCardDepData g) (m : ℕ), s.of_applyInProof m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ofApplyIdentity_4 s hi hValuePos_29 m
      simp only [key, hφ]
      exact ⟨leRflAbsurdLe (hDepPos_3 i).1, addBound_117 (hDepPos_3 i).2⟩
    · push_neg at hμ
      simp only [ofApplyEqZero _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).of_applyInProof m μ : ℝ) - (S (some (.inr j))).of_applyInProof m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).of_applyInProof m μ : ℝ) - (S (some (.inr j))).of_applyInProof m μ) ∧
        g.β * (((S none).of_applyInProof m μ : ℝ) - (S (some (.inr j))).of_applyInProof m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      have key : ∀ (s : DepTauCardDepData g) (m : ℕ), s.of_applyInProof m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ofApplyIdentity_4 s hi hValuePos_29 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := hinImpl i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra hNeInProof
          rcases Nat.lt_or_gt_of_ne hNeInProof with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hValuePos_29.1
        have coeffFinsupp_4 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hValuePos_29.2
        have e1 := expBound_39 g (show min l g.K ≤ i by omega)
        have e2 := expBound_39 g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have e3Impl : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le hT2Impl, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [ofApplyEqZero _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).of_applyInProof) (fun α => measurableConditionOfApply_4 (S α) (hf α))
    (fun α => ofApply_3 (S α)) (fun α => ofApplyLeOne_2 (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le hT2Impl) hlo hLoLeHi_2 hhi infinitePlaceInProof_41 hinterImpl hdiff N carrierInProof_13 carrierInProof_14 X T₀ T₁ cardInProof_129 cardInProof_131 hNormLeExp AlgebraicNumbersImpl U hU
    hU₀ hU₁ hQb hE hN hN' u u' hIdealGtElim hu hu' V₀ V₀' locInl algebraicNumbersHN hp hp' x x' hx hx'

end ZeroFreeHalfPlane
