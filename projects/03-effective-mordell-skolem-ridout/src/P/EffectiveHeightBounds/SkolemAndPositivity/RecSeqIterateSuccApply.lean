module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace

private lemma recStepIdentity_2 (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    recStep (N + 1) c v j.succ = recStep N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold recStep
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma recStepIdentity_3 (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (recStep (N + 1) c)^[k] u0 j.succ =
      (recStep N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfunImpl : (recStep N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (recStep (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [hfunImpl]
    exact recStepIdentity_2 N c _ hc j

theorem recSeqIterateSuccApply : LastRecSeqCondition := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [recSeq, Function.iterate_succ_apply', recStep, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have injectivePos_2 : 0 < n + 1 := by omega
    rw [recSeq, recSeq, dite_eq_left hpos, dite_eq_left injectivePos_2, Function.iterate_succ_apply',
      ← recStepIdentity_3 (n + 1) c u0 hc k ⟨0, injectivePos_2⟩]
    unfold recStep
    split_ifs with h
    · rfl
    · simp at h

end Arithmetic.Roth.Subspace
