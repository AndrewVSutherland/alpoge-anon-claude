module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

theorem valueEqZero_486 (m : ℕ) (v : PrimesResLargeErrData L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : rangeIoi_5 m (E.coneAckMembershipNe (logInProof_67 E v A)) (E.coneAckMembershipNe (E.logInProof_41 v V)) = 0 := by
  classical
  have topInProof_65 : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.tendstoGtElimDistinct i → μ ∈ E.g.tendstoGtElimDistinct i' → False := by
    intro i i' h μ hμ hμ'
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.hValuePos_2.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.hValuePos.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.framePre_2 j → μ ∈ E.framePre_2 j' → False := by
    intro j j' hjj μ hμ hμ'
    simp only [LocalResolutionData.framePre_2, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', hNotLtOfGt⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact topInProof_65 h μ hμt hNotLtOfGt
    · simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne hjj with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact topInProof_65 h μ hNotLtOfGt hμt
  have hptImpl : ∀ τ k μ, E.coneAckMembershipNe (logInProof_67 E v A) τ k μ * E.coneAckMembershipNe (E.logInProof_41 v V) τ k μ = 0 := by
    intro τ k μ
    simp only [LocalResolutionData.coneAckMembershipNe, logInProof_67, LocalResolutionData.logInProof_41]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hjj : j = j'
    · subst hjj
      by_cases hA : E.logInProof_8 (τ, j) ∈ A
      · have hNeInProof : E.logInProof_8 (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [hNeInProof]
      · simp [hA]
    · by_cases hμ : μ ∈ E.framePre_2 j
      · by_cases hμ' : μ ∈ E.framePre_2 j'
        · exact (hdisj hjj μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold rangeIoi_5 rangeIoi
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.coneAckMembershipNe (logInProof_67 E v A) τ k μ : ℝ) * (E.coneAckMembershipNe (E.logInProof_41 v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, hptImpl, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2

end
