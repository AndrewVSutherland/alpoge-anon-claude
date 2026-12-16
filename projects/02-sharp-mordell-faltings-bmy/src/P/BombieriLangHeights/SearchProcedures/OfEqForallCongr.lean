import P.BombieriLangHeights.SearchProcedures.SearchProcedure3

namespace Arithmetic.SearchHeights

namespace AvoidsCentersCondition_3

open MvPolynomial V.SchemeSetting

theorem aevalMvPolynomial_19 {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : SearchProcedure) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem getDMemL {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem valueNeZero_488 (hC : SearchProcedureMvPolynomialCondition) (extInProof_5 : PrimcodableComputableVarREPredData) (liminfInProof : PrimcodableREPredComputableData) {α : Type} [Primcodable α]
    {E : α → List SearchProcedure} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List SearchProcedure) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (extInProof_5.isZero (extInProof_5.sub (extInProof_5.sum (Computable.list_length.comp (hE.comp .fst))
      (extInProof_5.mul
        (p := fun q : (α × (ℕ × List SearchProcedure)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List SearchProcedure)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (extInProof_5.sum (n := fun b : α × (ℕ × List SearchProcedure) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (extInProof_5.int (f := fun _ : (α × (ℕ × List SearchProcedure)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (liminfInProof.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← aevalMvPolynomial z ((E a).getD i []), hz _ (getDMemL _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, hNeInProof⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← aevalMvPolynomial]⟩
    obtain ⟨d, hd, g, hg⟩ := mvPolynomialEqD _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem valueNeZero_631 (T : List ℕ) (D : SearchProcedure) (x : ℕ → ℂ) (hg : FilterCondition T x)
    (hD : D.val (comapEqValuation (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (comapEqValuation T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (comapEqValuation (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [aevalMvPolynomial_19 (comapEqValuation (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [getIdentity]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have hvalImpl : D.val (comapEqValuation T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [aevalMvPolynomial (comapEqValuation T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [getIdentity]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have hAevalGtElim : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← hvalImpl, h0])
  exact hAevalGtElim (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end AvoidsCentersCondition_3

open MvPolynomial V.SchemeSetting AvoidsCentersCondition_3 in
theorem ofEqForallCongr : AvoidsCentersCondition_3 := by
  intro hC extInProof_5 liminfInProof hDL getDInProof_4 relativeFormAvoidsCenters α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(valueNeZero_488 hC extInProof_5 liminfInProof hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [iffNotExistsNotAnd]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : ComputableEncodeBoundCondition fun (b : α × SearchProcedure) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : ComputableEncodeBoundCondition fun (b : α × SearchProcedure) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => comapEqValuation (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (searchProcedureAeval extInProof_5 hT)).2
    obtain ⟨E', hEImpl, hHEAnd⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × SearchProcedure =>
        ¬ aeval (fun l => comapEqValuation (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (extInProof_5.isZero (searchProcedureAeval extInProof_5 (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (liminfInProof.ex (liminfInProof.and hB.to_re (valueNeZero_488 hC extInProof_5 liminfInProof hEImpl))).of_eq fun a => ?_
    simp only [iffNotExistsNotAnd, ← hHEAnd, not_and, not_not, mvPolynomialIdentity_206]
    constructor
    · rintro ⟨D, hD, hvImpl⟩ x hx hg
      exact valueNeZero_631 (T a) D x hg (by rwa [aevalMvPolynomial_19]) (hvImpl x hx)
    · intro h
      obtain ⟨D, hD1, hD2Impl⟩ := relativeFormAvoidsCenters (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [aevalMvPolynomial_19] at hD1, fun x hx => hD2Impl x ((hRE a x).1 hx)⟩

end Arithmetic.SearchHeights
