import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open V.SchemeSetting SearchHeights

theorem rangeAll : RothConditionUniformCondition := by
  intro T hK hC α _ S hS hallImpl
  obtain ⟨F, -, hF⟩ := hC (α × ℕ) S hS
  have hD : ComputableEncodeBoundCondition fun (q : α × ℕ) (x : ℕ → ℂ) => ∀ c ∈ List.range (q.2 + 1), ¬S (q.1, c) x :=
    T.parInProof_3.all (R := fun (r : (α × ℕ) × ℕ) x => ¬S (r.1.1, r.2) x)
      (T.parInProof_3.comp (hC (α × ℕ) S hS) (f := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) (v := fun p => p.2)
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd) Computable.snd)
      (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.snd))
  have hex : ∀ a, ∃ M : ℕ, ∀ x, ¬∀ c ∈ List.range (M + 1), ¬S (a, c) x := by
    intro a
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK (fun i => F (a, i)) fun M => by
      obtain ⟨x, hx⟩ := h M
      exact ⟨x, fun i hi => (hF (a, i) x).1 (hx i (List.mem_range.2 (Nat.lt_succ_of_le hi)))⟩
    obtain ⟨c, hc⟩ := hallImpl a x
    exact (hF (a, c) x).2 (hx c) hc
  obtain ⟨N, hN, hNsImpl⟩ := T.enum.rEPred (T.empty _ _ hD).1 hex
  refine ⟨N, hN, fun a x => ?_⟩
  have h1 : ¬∀ c ∈ List.range (N a + 1), ¬S (a, c) x := hNsImpl a x
  push Not at h1
  obtain ⟨c, hc, hs⟩ := h1
  exact ⟨c, Nat.lt_succ_iff.1 (List.mem_range.1 hc), hs⟩

end Arithmetic.EffectiveFormImpl
