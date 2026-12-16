import P.ShafarevichVarieties.EffectiveSzpiroAndCount.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.FinitePlaceOpt
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl
open NumberField Height Real Module hMap_60

theorem inlInrPairIdentityMap : CharZeroAbsoluteValueCondition_3 → NumberFieldCondition_38 := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f cbImpl submoduleInProof_8 inlInr_2 pairIdentity t0 n0 h h' hy
  classical
  choose a ha using degreeOfLeN cs pairIdentity t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs inlInr_2 pairIdentity t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos inlInr_2 b.factorial_pos
  obtain ⟨s₁, h₁⟩ := sumEqSubmodule (fun i => f * ackMembership τ i) fun i => mul_ne_zero pairIdentity (normLeDeriv t0 i)
  obtain ⟨s₂, h₂⟩ := sumEqSubmodule J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := sumEqSubmodule (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := sumEqSubmodule (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := exceptionalLeLogHeight (fun i => f * ackMembership τ i) (fun i => mul_ne_zero pairIdentity (normLeDeriv t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * ackMembership τ i) = logHeight (ackMembership τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (ackMembership τ) pairIdentity]
    rfl
  have sl := infinitePlaceEqZero_4 M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (ackBound cbImpl submoduleInProof_8 inlInr_2) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      Arithmetic.V.infinitePlaceMult J u a a' := by
    rw [Arithmetic.V.infinitePlaceMult, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have addBound := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at addBound
      simp only [r2, addBound, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ valueNonneg_110 w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end SmoothHypersurfaces.EffectiveFormImpl
