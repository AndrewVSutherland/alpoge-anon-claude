import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.MkLeOfLeValMin'MemTheory

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem subLeMax_3 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem subIdentity_299 {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem subIdentity_211 {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem subPos_3 (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem qBound_10 (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have hNeInProof : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨j0Impl, hUnivEqMemErase, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) hNeInProof
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have hTne : T.Nonempty := ⟨j0Impl, Finset.mem_filter.2 ⟨hUnivEqMemErase, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem hTne)
    refine ⟨T.min' hTne, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure AckGtMapSubSwapData (p : Fin s → Fin s) : Prop where
  hLtInProof_9 : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  isOpenMemTarget : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  ackGt : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem AckGtMapSubSwapData.iBound (hp : AckGtMapSubSwapData β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.hLtInProof_9 i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem AckGtMapSubSwapData.iStrictBound_2 (hp : AckGtMapSubSwapData β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.iBound i) h

theorem AckGtMapSubSwapData.natDegreeEqZeroLocus (hp : AckGtMapSubSwapData β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra linearIndependentInProof_54
  have hli := not_le.1 linearIndependentInProof_54
  have h1 := hp.isOpenMemTarget i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem AckGtMapSubSwapData.eRealLeDeg (hp : AckGtMapSubSwapData β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.ackGt i q hq (le_antisymm h (hp.isOpenMemTarget i q hq))
  · exact (hp.iBound i).trans hq

theorem AckGtMapSubSwapData.ringHomIffBind (hp : AckGtMapSubSwapData β b p) {i l : Fin s} (hilImpl : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.natDegreeEqZeroLocus h) hilImpl
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.isOpenMemTarget l i hi).trans_lt h
    exact (subLeMax_3 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.natDegreeEqZeroLocus h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine subIdentity_211 β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have hEqImpl : i = p l := le_antisymm (hp.natDegreeEqZeroLocus h) (hp.ackGt l i hi he.symm)
    subst hEqImpl
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.iStrictBound_2 hpp
    have algebraMapInProof_162 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (subLeMax_3 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.ackGt l _ algebraMapInProof_162 (le_antisymm hle (hp.isOpenMemTarget l _ algebraMapInProof_162))
    exact absurd h3 (not_le.2 hq)

theorem AckGtMapSubSwapData.sumEqSub_9 (hp : AckGtMapSubSwapData β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.hLtInProof_9 l with hl | ⟨hl, hminImpl⟩
  · have hsetImpl : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hilImpl : i = l
      · subst hilImpl
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact subPos_3 β b hb hl.ne
      · rw [hp.ringHomIffBind hilImpl hl]
        simp [hilImpl]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.natDegreeEqZeroLocus h) (not_le.2 hl)
    rw [hsetImpl, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (hminImpl z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.natDegreeEqZeroLocus h).lt_or_eq with h' | h'
      · exact hminImpl i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem AckGtMapSubSwapData.supportEqHeight (hp : AckGtMapSubSwapData β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.sumEqSub_9 hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem AckGtMapSubSwapData.jIdentity_14 (hp : AckGtMapSubSwapData β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have hd0Impl : 0 < β (b i - b (p i)) := subPos_3 β b hb hi
  have hLogBound_44 : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact hd0Impl
  obtain ⟨j, hjmem, hCoeffEval⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, hLogBound_44⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjmem hCoeffEval
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (subIdentity_299 β (hjl.trans_eq hl.symm)).trans hl
  have hidImpl : β (b i - b j) ≤ β (b i - b (p i)) :=
    (subLeMax_3 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have hjne : j ≠ p i := by
    intro e
    rw [e, hl] at hjmem
    exact lt_irrefl _ hjmem
  have hmjImpl : p i < j := lt_of_le_of_ne (hp.eRealLeDeg hidImpl) (Ne.symm hjne)
  have hfarImpl : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (hCoeffEval j' h) (not_le.2 hj')
    rw [subIdentity_299 β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.hLtInProof_9 j with h | ⟨_, h⟩
    · exact h
    · exact absurd hmjImpl (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.isOpenMemTarget j _ hmjImpl) (hfarImpl _ hpj)
  have hMapSubSwap : p j = p i := by
    refine le_antisymm (hp.ackGt j _ hmjImpl (hjm.trans hdj.symm)) (hp.eRealLeDeg ?_)
    exact (subLeMax_3 β _ (b j) _).trans (max_le hidImpl hdj.le)
  refine ⟨j, hMapSubSwap, hjm, hjmem, fun j' hPrimeEqBy_2 hj' => ?_⟩
  have hSubEqMapSubSwap : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hSubIdentity_51 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (subIdentity_299 β (hSubEqMapSubSwap.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.isOpenMemTarget j' j h
    rw [hPrimeEqBy_2, hSubIdentity_51] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (subLeMax_3 β _ (b l) _).trans_lt (max_lt hSubEqMapSubSwap hjmem)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (hCoeffEval j' hj') (not_le.2 h)

end Arithmetic.Parshin.Val.MkLeOfLeValMin'MemTheory

namespace Arithmetic.Parshin.Val

theorem unfoldQBound : ArithmeticValCondition_2 := by
  unfold ArithmeticValCondition_2 ValuationInjectiveCondition
  intro k _ β s b hb
  choose p hA hB hC using MkLeOfLeValMin'MemTheory.qBound_10 β b
  have hp : MkLeOfLeValMin'MemTheory.AckGtMapSubSwapData β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.supportEqHeight hb u r hr, fun i hi l hl => hp.jIdentity_14 hb hi hl⟩

end Arithmetic.Parshin.Val
