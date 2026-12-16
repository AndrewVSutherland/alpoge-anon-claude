import P.ArithmeticMiyaokaYau.SearchProcedure.Congr
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open V.SchemeSetting SearchHeights Encodable NatDegreeListProdLeSumLeLengthTheory

theorem rangeIdentityMatrix : LamConditionCondition_2 := by
  intro _T S L SubmoduleCompletionIterateCondition dataInProof_11 enumInProof_3 P _ V κ a R hκ hR
  obtain ⟨G, analyticAtId, SubmoduleCompletionIterateCondition⟩ := SubmoduleCompletionIterateCondition
  obtain ⟨W, rangeIdentity_4, hL⟩ := L
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := rangeIdentity_4
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hR
  have matrixInProof_26 := hκ.2
  have tB := lamInProof.lamInProof_17 cBImpl
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode searchProcedure_10)) + G (2 * encode searchProcedure_10) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy hcountImpl => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have natAddInProof_5 : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : SearchProcedureEncodeCondition (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine SearchProcedureEncodeCondition.congr' (SearchProcedureEncodeCondition.supportEqAlgebraMap hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [natAddInProof_5]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have hEqImpl : SearchProcedureEncodeCondition (G (Nat.card (κ π) + G (2 * encode searchProcedure_10)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    SubmoduleCompletionIterateCondition.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => SearchProcedureEncodeCondition.mono' (encodeSearchProcedure S SubmoduleCompletionIterateCondition _ _) (by omega)
  have hV : SearchProcedureEncodeCondition (G (2 * encode searchProcedure_10)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    encodeSearchProcedure S SubmoduleCompletionIterateCondition _ _
  let ValuationSubringOverCondition : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := SubmoduleCompletionIterateCondition.all _ (Fin 3) ValuationSubringOverCondition (c π + G (Nat.card (κ π) + G (2 * encode searchProcedure_10)) + G (2 * encode searchProcedure_10) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact SearchProcedureEncodeCondition.mono' hA (by omega)
      · exact SearchProcedureEncodeCondition.mono' hEqImpl (by omega)
      · exact SearchProcedureEncodeCondition.mono' hV (by omega)
  have hQ := SubmoduleCompletionIterateCondition.ex (Option (κ π)) (V π) (fun z => ∀ j, ValuationSubringOverCondition j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', hEImpl, hO⟩ := SubmoduleCompletionIterateCondition.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode searchProcedure_10)) + G (2 * encode searchProcedure_10) + 3)) + Nat.card (κ π))
    (SearchProcedureEncodeCondition.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, logGtRec t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', addIdentity_157]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ ArithmeticSearchHeightsCondition E' (logGtRec t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, hNeInProof, hcaseImpl⟩ := hL E' x'
  have hpB : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode searchProcedure_10)) + G (2 * encode searchProcedure_10) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (mBImpl hEImpl))
  obtain ⟨hfin, -⟩ := ncardLeEncode S p x' hNeInProof
  rcases hcaseImpl with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := logGtRec (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have logHeightLeFinrank : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (SearchProcedure.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (logGtRec t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, unfoldSearchProcedureGt]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, aIdentity_35]
      · simp only [Function.comp, v₀, x', addIdentity_157]
        split_ifs <;> simp
    refine ⟨_, (S.primrecInProof_2 _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [logHeightLeFinrank]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := hNeInProof
      exact ⟨t, by rw [logHeightLeFinrank]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (logGtRec t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using hcountImpl.union (hfin.subset hsub).countable) not_countable_complex

end Arithmetic.EffectiveFormImpl
