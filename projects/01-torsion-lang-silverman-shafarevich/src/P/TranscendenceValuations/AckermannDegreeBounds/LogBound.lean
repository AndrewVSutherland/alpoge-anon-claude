import P.TranscendenceValuations.AckermannDegreeBounds.AbelianHeights
import P.TranscendenceValuations.AckermannDegreeBounds.AckMonoRightAck
set_option autoImplicit false

namespace AckAddDivTheory.Z
open MvPolynomial hiding funext
open ValuationHeightToolkit FunctionFieldHeights UniformBoundedness UniformBoundedness.Y EffectiveElimination EffectiveElimination.C SmallPointsDescent SmallPointsDescent.Z Matrix
open Module (finrank)
attribute [local irreducible] iteratedTower

theorem ackBound_33 {i c : ℕ} {f : ℕ → ℕ} (b : Bd i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (ackIdentity _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (xBound 0 _)).trans (ackLeTrans 0 x)))
theorem kLeSubMembership (k : ℕ) : k ≤ subMembership k := powBoundInProof_284 (Nat.zero_le _) le_rfl
theorem subMembershipLeAck {k : ℕ} (h : 2 ≤ k) : (T 50 k * subMembership k + 2) * W (subMembership k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ subMembership (n + 2) := powBoundInProof_284 (Nat.zero_le _) le_rfl
  have b : Bd 5 _ fun x => T 3 (W (subMembership x)) := (containsSpecialLinearLeTrans (by omega) 3).comp (Bd.comp (c := 17) (f := W) (fun x => (ackBoundLeRfl x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (ackBoundLeRfl.valuationBound_10 (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((cMFieldProperties 3 0 (.mul (.add (.mul (.subInProof_2 (cardLeMinpoly 0 (submoduleInProof_47 50 l))) (.subInProof_2 (cardLeMinpoly 0 (xBound_7 _)))) .ackBound) (.subInProof_2 (xBound_2 0 _)))).trans
    (ackBound_33 b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem logBound_20 {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (xBound_2 1 _).trans (xBound_7 (T 1 (ack 7 (m + 3))))
  replace l := l.trans (monotoneInProof_12 (cMFieldProperties 1 0 (.add (.subInProof_2 (cardLeMinpoly 0 a)) (.subInProof_2 (xBound_2 0 _))) le_rfl))
  refine ((cMFieldProperties 3 0 (.mul (.subInProof_2 (cardLeMinpoly 0 w)) (.pow (.subInProof_2 (cardLeMinpoly 0 (d.trans (a.trans w)))) (.subInProof_2 (cardLeMinpoly 0 l))))).trans
    (ackBound_33 ((containsSpecialLinearLeTrans (by omega) 3).comp (ackBoundLeRfl.comp (containsSpecialLinearLeTrans (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end AckAddDivTheory.Z
