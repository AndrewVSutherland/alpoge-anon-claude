module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem idealEqGetD (hC : CoreIdealCondition) (n : ℕ) (ρ : List othersInProof_2) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (coreInProof_3 : List othersInProof_2),
      Ideal.ofList ((ρ ++ coreInProof_3).map (othersInProof_2.aevalIdentity_20 n)) = J →
      ∃ l : List OthersDegreeLeadingOthersData,
        (∀ t < l.length, (l.getD t default).check n ρ
          (coreInProof_3 ++ (l.map (OthersDegreeLeadingOthersData.deltaInProof n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ coreInProof_3 ++ l.map (OthersDegreeLeadingOthersData.deltaInProof n)).map (othersInProof_2.aevalIdentity_20 n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro coreInProof_3 hJImpl
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ coreInProof_3).map (othersInProof_2.aevalIdentity_20 n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ coreInProof_3 fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (coreInProof_3 ++ [s.deltaInProof n])).map (othersInProof_2.aevalIdentity_20 n)) := by
      rw [← hJImpl]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (coreInProof_3 ++ [s.deltaInProof n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem hconstAppendNil : OfListCondition := by
  intro hS hN hC n ρ
  obtain ⟨haddImpl, -, -, -, hconst, -, -, -, -, hsum, hHconst_3, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := idealEqGetD hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (OthersDegreeLeadingOthersData.deltaInProof n)) (C c) hmem
  have hlen1 : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have hlen2 : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (OthersDegreeLeadingOthersData.deltaInProof n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (OthersDegreeLeadingOthersData.deltaInProof n)) := by
    rw [← List.zip_append hlen1, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : othersInProof_2.allFilterRange n (othersInProof_2.add (othersInProof_2.foldrInProof ((cs.take ρ.length).zip ρ))
      (othersInProof_2.foldrInProof ((cs.drop ρ.length).zip (l.map (OthersDegreeLeadingOthersData.deltaInProof n)))))
      (othersInProof_2.const c) = true := by
    rw [hHconst_3, haddImpl, hsum, hsum, hconst]
    exact hcs
  have hallImpl : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (OthersDegreeLeadingOthersData.deltaInProof n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [deltaFoldr, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, hlen1⟩, hlen2⟩, heq⟩, hallImpl⟩

end Arithmetic.AbelianHeights
