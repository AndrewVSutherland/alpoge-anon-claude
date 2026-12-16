import P.BombieriLangHeights.SearchProcedures.MvPolynomialEqD

namespace Arithmetic.SearchHeights

namespace AvoidsCentersCondition_3

open MvPolynomial V.SchemeSetting

theorem aevalMvPolynomial {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem getIdentity {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    comapEqValuation T x l = if h : l < T.length then x T[l] else 0 := by
  unfold comapEqValuation
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def searchProcedure_14 (T : List ℕ) : List SearchProcedure := T.map fun j => [(false, [j])]

theorem primrecSearchProcedure_8 : Primrec searchProcedure_14 :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem searchProcedureGetD_2 (T : List ℕ) (l : ℕ) : ((searchProcedure_14 T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = comapEqValuation T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [getIdentity]
  split_ifs with h
  · simp [searchProcedure_14, List.getD_eq_getElem?_getD, h, SearchProcedure.val]
  · simp [searchProcedure_14, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), SearchProcedure.val]

theorem searchProcedureAeval (extInProof_5 : PrimcodableComputableVarREPredData) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    SearchProcedureComputableCondition fun b : α × SearchProcedure => aeval (fun l => comapEqValuation (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  extInProof_5.subst (p := fun b : α × SearchProcedure => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => comapEqValuation (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (searchProcedure_14 (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (primrecSearchProcedure_8.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => searchProcedureGetD_2 _ _⟩

theorem mvPolynomialIdentity_206 {R : Type} [CommRing R] (T : List ℕ) (D : SearchProcedure) (x : ℕ → R) :
    aeval x (aeval (fun l => comapEqValuation T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (comapEqValuation T x) := by
  rw [aevalMvPolynomial (comapEqValuation T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [getIdentity, getIdentity]
  split_ifs <;> simp

theorem iffNotExistsNotAnd (E : List SearchProcedure) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ ArithmeticSearchHeightsCondition E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, hNeInProof⟩ := h (normLeBoundedContinuousFunction x y)
    exact hNeInProof (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : normLeBoundedContinuousFunction (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold normLeBoundedContinuousFunction
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end AvoidsCentersCondition_3

end Arithmetic.SearchHeights
