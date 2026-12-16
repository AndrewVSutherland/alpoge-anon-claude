import P.EffectiveHeightBounds.SkolemAndPositivity.PositivityOrderFive
import P.EffectiveHeightBounds.SkolemAndPositivity.AlgebraMapLam
import P.EffectiveHeightBounds.SkolemAndPositivity.NatDegreeLeRfl
import P.EffectiveHeightBounds.SkolemAndPositivity.RangeFoldr
import P.EffectiveHeightBounds.LinearRecurrences.RecurrenceCharPolyHfdeg

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem natDegreeEqZero_4 {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (algebraMapLam β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : algebraMapLam β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold algebraMapLam
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem univImageEq {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassForm u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = expPolySum β' Q' m)
    (h0Impl : ∀ j, β' j ≠ 0) (i : Fin s) : algebraMapLam β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have hmemImpl : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h0Impl⟩
  have hz := valueEqZero_56 natDegreeLeRfl S h0
    (fun b => algebraMapLam β Q b - algebraMapLam β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, evalEqExpPolySum β Q S hmem,
        evalEqExpPolySum β' Q' S hmemImpl, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← unfoldSumEqSingleEq_2 Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem natDegreeEqZero_6 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : IsClassForm u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, hform⟩ := recurrenceCharPolyHfdeg k H a u hu
  have hvalImpl : ∀ m, (u (L * m + r) : ℂ) =
      expPolySum (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (hform (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold expPolySum
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have hNeInProof : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← univImageEq h hvalImpl hNeInProof i]
  exact natDegreeEqZero_4 _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem simpleListDominant :
    ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init) := by
  intro a init h
  have hrec : IsRecList a init := ⟨h.1, h.2.2⟩
  obtain ⟨hlinImpl, h0, ha, hi⟩ := initEqZeroOrPos a init hrec
  have hs : IsSimpleRecurrence a.length (initNatAbs a init) (fun i => a.get i)
      (listRecurrence a init) := ⟨hlinImpl, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q hform _
  show ((dominantIndices β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (natDegreeEqZero_6 hs hform i).le)

theorem positivitySimple :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) := by
  obtain ⟨f, hf, hdec⟩ := positivitySimpleDominant.1
  exact ⟨f, hf, fun a init h =>
    hdec a init (simpleListDominant a init h).1 (simpleListDominant a init h).2⟩

theorem ultimatePositivitySimple :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m) := by
  obtain ⟨g, hg, hdec⟩ := positivitySimpleDominant.2
  exact ⟨g, hg, fun a init h =>
    hdec a init (simpleListDominant a init h).1 (simpleListDominant a init h).2⟩

end Arithmetic.Roth.Positivity
