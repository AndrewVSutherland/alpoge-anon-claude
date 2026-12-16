import P.ArithmeticMiyaokaYau.SearchProcedure.NotInPrime

noncomputable section

namespace Arithmetic.EffectiveFormImpl.ArithmeticCondition_71

open V.SchemeSetting SearchHeights Encodable

variable {α : Type} [Primcodable α]

@[reducible] def ValuationCondition (E : α → List SearchProcedure) (a : α) (c : MonicCondition) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬notInPrime E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(subalgebraInProof o x ∧ ArithmeticSearchHeightsCondition (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬subalgebraInProof (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬subalgebraInProof o x)

@[reducible] def centerInvariant : RingExpCharProveClosedDistance ⊕ PostCarrier → PostCarrier := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def IsAdmissibleImpl (E : α → List SearchProcedure) (a : α) : RingExpCharProveClosedDistance ⊕ PostCarrier → Prop :=
  Sum.elim (fun p => ∀ z, ¬notInPrime E (a, p) z) fun o => ∀ x, ¬(subalgebraInProof o x ∧ ArithmeticSearchHeightsCondition (E a) x)

theorem rEPredGtValuationCondition (T : BallEtaleSizedIteratesData) {E : α → List SearchProcedure} (hE : Computable E) :
    REPred fun b : α × MonicCondition => ValuationCondition E b.1 b.2 := by
  have hB := (T.empty _ _ (notInPrimeGt T hE)).1
  have depInProof_133 : ComputableEncodeBoundCondition fun (a : α) x => ArithmeticSearchHeightsCondition (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have hOB : ComputableEncodeBoundCondition fun (q : α × PostCarrier) x => subalgebraInProof q.2 x ∧ ArithmeticSearchHeightsCondition (E q.1) x :=
    T.parInProof_3.and (T.parInProof_3.comp (searchProcedureGtSubalgebra T).1 Computable.snd Computable.snd)
      (T.parInProof_3.comp depInProof_133 Computable.fst Computable.snd)
  have hO := (T.empty _ _ hOB).1
  have hIdealEqPosOfNeZero_2 : ComputableEncodeBoundCondition fun (q : (α × MonicCondition) × RingExpCharProveClosedDistance) x => ¬subalgebraInProof (q.2.1, q.2.2.2.2.1) x :=
    T.parInProof_3.comp (searchProcedureGtSubalgebra T).2 ((computableGt_115.comp Computable.snd).pair (computableGt_92.comp Computable.snd))
      Computable.snd
  have hNO : ComputableEncodeBoundCondition fun (q : (α × MonicCondition) × PostCarrier) x => ¬subalgebraInProof q.2 x :=
    T.parInProof_3.comp (searchProcedureGtSubalgebra T).2 Computable.snd Computable.snd
  have hHcardIdentity : ComputableEncodeBoundCondition fun (b : α × MonicCondition) x =>
      (∀ p ∈ b.2.1, ¬subalgebraInProof (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬subalgebraInProof o x :=
    T.parInProof_3.and (T.parInProof_3.all hIdealEqPosOfNeZero_2 (Computable.fst.comp Computable.snd))
      (T.parInProof_3.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ hHcardIdentity).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × MonicCondition) × RingExpCharProveClosedDistance => ∀ z, ¬notInPrime E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun optionEquivLeftInProof_2 : (α × MonicCondition) × PostCarrier => ∀ x, ¬(subalgebraInProof optionEquivLeftInProof_2.2 x ∧ ArithmeticSearchHeightsCondition (E optionEquivLeftInProof_2.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem existsValuationCondition_3 (T : BallEtaleSizedIteratesData) (hK : SearchProcedureCondition) (artinLSeries_19 : SearchProcedureCondition_2) (enumInProof : RealRangeCondition) (E : α → List SearchProcedure)
    (a : α) : ∃ c, ValuationCondition E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (searchProcedureGtSubalgebra T).2
  have hcov : ∀ x, ∃ s, IsAdmissibleImpl E a s ∧ subalgebraInProof (centerInvariant s) x := by
    intro x
    by_cases hx : ArithmeticSearchHeightsCondition (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, hsecImpl⟩ := enumInProof (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, oneLeExpExp, c, hc, hNeInProof⟩
      apply hNeInProof
      have := hsecImpl (fun i => z (i + 1)) hA' hd' (z 0) oneLeExpExp c hc
      rwa [addEqZ] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := artinLSeries_19 (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List SearchProcedure := fun i =>
    (decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i).elim [] fun s => if IsAdmissibleImpl E a s then G (centerInvariant s) else []
  have triv : ∀ x, ArithmeticSearchHeightsCondition [] x := fun x => ⟨x, by simp⟩
  have hEncodeEqCenterInvariant : ∀ s, IsAdmissibleImpl E a s → E' (encode s) = G (centerInvariant s) := fun s hs => by
    show Option.elim (decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have hEnum : ∀ i x, ¬ArithmeticSearchHeightsCondition (E' i) x →
      ∃ s, decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i = some s ∧ IsAdmissibleImpl E a s ∧ subalgebraInProof (centerInvariant s) x := by
    intro i x h
    cases hd : decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : IsAdmissibleImpl E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (centerInvariant s) := by
          show Option.elim (decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬ArithmeticSearchHeightsCondition (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [hEncodeEqCenterInvariant s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (RingExpCharProveClosedDistance ⊕ PostCarrier) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := RingExpCharProveClosedDistance ⊕ PostCarrier) i).filter fun s => decide (IsAdmissibleImpl E a s)
  have hL : ∀ s ∈ L, IsAdmissibleImpl E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, hsh⟩ := hN x
    obtain ⟨s, hd, hs, hinImpl⟩ := hEnum i x hsh
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) hinImpl
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) hinImpl

end Arithmetic.EffectiveFormImpl.ArithmeticCondition_71
