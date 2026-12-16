import P.ArithmeticMiyaokaYau.SearchProcedure.IffEncode
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open V.SchemeSetting SearchHeights Encodable NatDegreeListProdLeSumLeLengthTheory_2

theorem rangeIdentityAckBound : LamConditionCondition_6 := by
  intro _T S L SubmoduleCompletionIterateCondition D Γ R hR
  obtain ⟨G, analyticAtId, SubmoduleCompletionIterateCondition⟩ := SubmoduleCompletionIterateCondition
  obtain ⟨W, rangeIdentity_4, hL⟩ := L
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := rangeIdentity_4
  have hT : SubmoduleAckBoundCondition (Γ.ackBound fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).denumerableIdentity (Hom.reflImpl (Γ.ackBound fun _ => Unit)) fun _ => ()
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hR _ (Hom.ackBound_11 Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (lamInProof.lamInProof_17 cBImpl).comp (analyticAtId.comp algebraMapIdentity_3), fun π x hcountImpl => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', hEImpl, hO⟩ := SubmoduleCompletionIterateCondition.order ℕ (fun z => ArithmeticSearchHeightsCondition E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ ArithmeticSearchHeightsCondition E' (logGtRec t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine iffEncode S fun i hi => ?_
    rcases hviImpl : v i with _ | u | u
    · simp [w, hviImpl]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', hviImpl, h1, addIdentity_157]
    · simp [w, hviImpl, aIdentity_35]
  obtain ⟨p, hp, hNeInProof, hcaseImpl⟩ := hL E' x'
  have hpB : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (mBImpl hEImpl))
  obtain ⟨hfin, hcard⟩ := ncardLeEncode S p x' hNeInProof
  rcases hcaseImpl with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (logGtRec t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans hpB)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (logGtRec t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using hcountImpl.union (hfin.subset hsub).countable) not_countable_complex

end Arithmetic.EffectiveFormImpl
