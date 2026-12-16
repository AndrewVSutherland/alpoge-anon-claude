module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem disjointKeyEq {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) :
    rangeIoi_5 F.m' (E.coneAckMembershipNe F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have hDisjointEqBy_2 : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.tendstoGtElimDistinct s) (E.g.tendstoGtElimDistinct t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.tendstoGtElimDistinct s) (E.g.tendstoGtElimDistinct t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.hValuePos.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.hValuePos_2.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have hDisjointEqBy_5 : ∀ a b : ℕ, a ≠ b → Disjoint (E.framePre_2 a) (E.framePre_2 b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.framePre_2 a) (E.framePre_2 b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [LocalResolutionData.framePre_2, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hytImpl⟩ := hy
      simp only [LocalResolutionData.framePre, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (hDisjointEqBy_2 s t h2.ne) hxs hytImpl
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.framePre_2 F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [LocalResolutionData.framePre_2, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.hValuePos (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.framePre_2 F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have hIntegralIdentity_7 : ∀ t : ℕ, ∫ μ in E.g.tendstoGtElimDistinct t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.hValuePos (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.hValuePos (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.hValuePos.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.hValuePos_2]
    rw [TendstoFinsetSumCondition.tendstoGtElimDistinct, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.hValuePos.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have hFramePreIdentity : ∫ μ in E.framePre_2 F.i, μ⁻¹ = E.localResolutionData_2 := by
    rw [LocalResolutionData.framePre_2, integral_biUnion_finset (s := fun t => E.g.tendstoGtElimDistinct t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [hIntegralIdentity_7, Finset.sum_const, LocalResolutionData.framePre, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.hLe_11; omega), Nat.cast_one, LocalResolutionData.localResolutionData_2]
    · intro s _ t _ hst
      exact hDisjointEqBy_2 s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.hValuePos (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have hstepImpl : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.hAddEqExp j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.hValuePos.le (by linarith [E.sc.tEqLeSelfPowLe])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.hValueEqZero_8 k hk]
    · have h := antitone_nat_of_succ_le hstepImpl (le_of_lt (not_le.mp hk))
      rw [F.hValueEqZero_8 F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.framePre_2 F.i → E.coneAckMembershipNe F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [LocalResolutionData.coneAckMembershipNe]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.framePre_2 j := fun h => Set.disjoint_left.mp (hDisjointEqBy_5 F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.fderivIdentityLtPow) h
  have htermImpl : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.coneAckMembershipNe F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.localResolutionData_2 * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have hptImpl : ∀ μ, ((E.coneAckMembershipNe F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.framePre_2 F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.framePre_2 F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [LocalResolutionData.LocalLogConditionRLeTopLeData.e, LocalResolutionData.toNNRealFramePre, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [LocalResolutionData.LocalLogConditionRLeTopLeData.e, LocalResolutionData.toNNRealFramePre, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ hptImpl), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, hFramePreIdentity]
    ring
  have hSumEqRange : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.hValueEqZero_8 k (by simpa using hk), zero_mul]
  unfold rangeIoi_5 rangeIoi
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => htermImpl k, ← Finset.sum_div, ← Finset.mul_sum,
      LocalResolutionData.LocalLogConditionRLeTopLeData.γ, hSumEqRange]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [LocalResolutionData.LocalLogConditionRLeTopLeData.e, LocalResolutionData.toNNRealFramePre, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory

end
