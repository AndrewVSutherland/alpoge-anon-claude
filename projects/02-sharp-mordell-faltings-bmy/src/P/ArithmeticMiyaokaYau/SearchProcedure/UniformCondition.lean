import P.ArithmeticMiyaokaYau.SearchProcedure.Transfer

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open V.SchemeSetting SearchHeights Encodable UniformCondition

theorem uniformCondition : UniformCondition := by
  intro T leRflLtPowSelf SL hK hC hS
  have depInProof_133 : ComputableEncodeBoundCondition fun (E : List SearchProcedure) u => ArithmeticSearchHeightsCondition E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨subalgebraInProof_29, -, hEcImpl⟩ := hC (List SearchProcedure) _ depInProof_133
  have hex : ∀ E x, ∃ p : SearchProcedure, ArithmeticEffectiveFormCondition_18 (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := leRflLtPowSelf.avoid ℕ x ∅ Set.countable_empty
    by_cases h : ArithmeticSearchHeightsCondition E (logGtRec t₁ x)
    · obtain ⟨p, hp, hvImpl⟩ := sMemEval T leRflLtPowSelf hK (subalgebraInProof_29 E) x t₁ ht₁ fun h' => (hEcImpl E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => hvImpl t ((hEcImpl E _).1 ht)⟩
    · obtain ⟨p, hp, hvImpl⟩ := sMemEval T leRflLtPowSelf hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl hvImpl⟩
  have hdSImpl : ComputableEncodeBoundCondition fun (q : List SearchProcedure × ℕ) x => ArithmeticEffectiveFormCondition_18 (q.1, (decode₂ SearchProcedure q.2).getD []) x :=
    T.parInProof_3.comp (searchProcedureGt T hC) (f := fun q : List SearchProcedure × ℕ => (q.1, (decode₂ SearchProcedure q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List SearchProcedure × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, hNsImpl⟩ := hS (List SearchProcedure) _ hdSImpl fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show ArithmeticEffectiveFormCondition_18 (E, (decode₂ SearchProcedure (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, evalRingHomInProof_6, hG⟩ := SL.prog (List SearchProcedure) ℕ N hN
  refine ⟨G, evalRingHomInProof_6, fun E x => ?_⟩
  obtain ⟨c, hc, hgood⟩ := hNsImpl E x
  have hg : ArithmeticEffectiveFormCondition_18 (E, (decode₂ SearchProcedure c).getD []) x := hgood
  cases hd : decode₂ SearchProcedure c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [SearchProcedure.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : ArithmeticEffectiveFormCondition_18 (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end Arithmetic.EffectiveFormImpl
