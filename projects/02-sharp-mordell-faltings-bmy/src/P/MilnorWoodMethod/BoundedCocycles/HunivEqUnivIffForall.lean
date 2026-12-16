import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private noncomputable def dualNumber_7 (i : Fin d) : DualNumberInProof d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem dualNumberIdentity_6 (i k : Fin d) : dualNumber_7 i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem dualNumberEqCount (i : Fin d) (l : List (Fin d)) :
    dualNumber_7 i (matrixNeNatAbs l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons a l ih =>
    have hw : matrixNeNatAbs (a :: l) = gen a * matrixNeNatAbs l := by simp [matrixNeNatAbs]
    rw [hw, map_mul, ih, dualNumberIdentity_6, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem dualNumberIdentity_5 (i : Fin d) (P : Finset (Fin d)) :
    dualNumber_7 i (cardLeAdd P) = if i ∈ P then -1 else 1 := by
  rw [cardLeAdd, dualNumberEqCount]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem hunivEqUnivIffForall : UnivSubgroupCondition_2 := by
  intro d P
  refine ⟨fun hNeInProof huniv hmem => ?_, fun hlowImpl => ?_⟩
  · obtain ⟨i, hi⟩ := hNeInProof
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (dualNumber_7 i) hn
    have hj' := congrArg (dualNumber_7 j) hn
    rw [map_zpow, dualNumberIdentity_5, dualNumberIdentity_5] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have permInProof_11 := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine permInProof_11.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact hlowImpl a ha b hb
    have hallImpl : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [cardLeAdd, cardLeAdd, cardLeAdd, matrixNeNatAbs, matrixNeNatAbs, matrixNeNatAbs, hallImpl, ← List.prod_append, ← List.map_append,
      hsplit]

end Arithmetic.MilnorWood.Order
