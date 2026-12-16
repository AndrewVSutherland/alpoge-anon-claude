import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy.IsClosedMapIsProperMapTheory

variable {k d : ℕ}

private lemma evalEqSum_8 (u : ComputableIrreducibleCondition k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : CardZModCondition k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [ComputableIrreducibleCondition.F, eval_finsetSum]

private lemma normLeB (hk : 0 < k) (u : ComputableIrreducibleCondition k d) (T Y : ℂ) (h : (u.F T).IsRoot Y) :
    ‖Y‖ ≤ max 1 (‖T‖ ^ (k + 1) + ∑ p : CardZModCondition k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) := by
  rcases le_or_gt ‖Y‖ 1 with hY | hY
  · exact le_max_of_le_left hY
  refine le_max_of_le_right ?_
  have oneLeExpExp : Y ^ k = T ^ (k + 1) - ∑ p : CardZModCondition k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
    have := h.eq_zero
    rw [evalEqSum_8] at this
    linear_combination this
  have h1 : 1 ≤ ‖Y‖ ^ (k - 1) := one_le_pow₀ hY.le
  have hbound : ‖Y‖ ^ k ≤ (‖T‖ ^ (k + 1) + ∑ p : CardZModCondition k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) * ‖Y‖ ^ (k - 1) := by
    calc ‖Y‖ ^ k = ‖Y ^ k‖ := (norm_pow _ _).symm
      _ ≤ ‖T ^ (k + 1)‖ + ‖∑ p : CardZModCondition k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ)‖ := by
        rw [oneLeExpExp]; exact norm_sub_le _ _
      _ ≤ ‖T‖ ^ (k + 1) + ∑ p : CardZModCondition k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (p.1.2 : ℕ) := by
        gcongr
        · rw [norm_pow]
        · refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ ‖T‖ ^ (k + 1) * ‖Y‖ ^ (k - 1) + ∑ p : CardZModCondition k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (k - 1) := by
        gcongr with p
        · exact le_mul_of_one_le_right (by positivity) h1
        · exact hY.le
        · have := (p.1.2).isLt; omega
      _ = _ := by rw [add_mul, Finset.sum_mul]
  have hk' : ‖Y‖ ^ k = ‖Y‖ * ‖Y‖ ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk'] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

theorem isClosedMapGt (hk : 0 < k) :
    IsClosedMap fun z : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1 := by
  have hcont : Continuous fun z : (ComputableIrreducibleCondition k d × ℂ) × ℂ => (z.1.1.F z.1.2).eval z.2 := by
    simp only [evalEqSum_8]
    fun_prop
  have hZImpl : IsClosed {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ | (z.1.1.F z.1.2).IsRoot z.2} :=
    isClosed_eq hcont continuous_const
  have hembImpl := hZImpl.isClosedEmbedding_subtypeVal
  refine IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩)
  have hbc : ContinuousOn (fun w : ComputableIrreducibleCondition k d × ℂ =>
      max 1 (‖w.2‖ ^ (k + 1) + ∑ p : CardZModCondition k, ‖w.1.1 p‖ * ‖w.2‖ ^ (p.1.1 : ℕ))) K := by
    fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hbc
  refine (hembImpl.isCompact_preimage (hK.prod (isCompact_closedBall (0 : ℂ) B))).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop)) ?_
  rintro ⟨⟨w, Y⟩, hY⟩ hw
  refine ⟨hw, ?_⟩
  simp only [mem_closedBall, dist_zero_right]
  exact (normLeB hk w.1 w.2 Y hY).trans (hB ⟨w, hw, rfl⟩)

end Arithmetic.MilnorWood.RootMonodromy.IsClosedMapIsProperMapTheory
