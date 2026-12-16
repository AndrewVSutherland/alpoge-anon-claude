import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace NatDegreeListProdLeSumLeLengthTheory
open V.SchemeSetting SearchHeights Encodable

theorem aIdentity_35 {R : Type} (a : R) (x : ℕ → R) : logGtRec a x 0 = a := rfl
theorem addIdentity_157 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : logGtRec a x (k + 1) = x k := rfl

theorem prodIdentity_12 {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + SearchProcedure.val y p := by
  simp only [SearchProcedure.val, List.map_cons, List.sum_cons]

theorem unfoldSearchProcedureGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : SearchProcedure) :
    f (SearchProcedure.val y p) = SearchProcedure.val (f ∘ y) p := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [prodIdentity_12, prodIdentity_12, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem searchProcedureLeB (p : SearchProcedure) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (SearchProcedure.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [prodIdentity_12]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem ncardLeEncode (S : AddSubmonoidCoeffCondition) (p : SearchProcedure) (x : ℕ → ℂ) (h : ∃ t, p.val (logGtRec t x) ≠ 0) :
    {t | p.val (logGtRec t x) = 0}.Finite ∧ {t | p.val (logGtRec t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := SearchProcedure.val (logGtRec Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = SearchProcedure.val (logGtRec t x) p := by
    intro t
    have := unfoldSearchProcedureGt (Polynomial.evalRingHom t) (logGtRec Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [aIdentity_35, addIdentity_157]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have hdegImpl : P.natDegree ≤ encode p := searchProcedureLeB p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [addIdentity_157]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | SearchProcedure.val (logGtRec t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdegImpl)

theorem iffEncode (S : AddSubmonoidCoeffCondition) {E : List SearchProcedure} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    ArithmeticSearchHeightsCondition E x ↔ ArithmeticSearchHeightsCondition E x' :=
  ⟨S.isOpenMemTarget E x x' h, S.isOpenMemTarget E x' x fun i hi => (h i hi).symm⟩

theorem SearchProcedureEncodeCondition.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (hb : b ≤ b') : SearchProcedureEncodeCondition b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem SearchProcedureEncodeCondition.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (e : ∀ y, S y ↔ R y) :
    SearchProcedureEncodeCondition b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def searchProcedure_10 : SearchProcedure := [(false, [0]), (true, [1])]

theorem searchProcedureEqSub {R : Type} [CommRing R] (f : ℕ → R) : SearchProcedure.val f searchProcedure_10 = f 0 - f 1 := by
  simp [SearchProcedure.val, searchProcedure_10]
  ring

theorem encodeSearchProcedure (S : AddSubmonoidCoeffCondition) {G : ℕ → ℕ} (SubmoduleCompletionIterateCondition : PureMvPolynomialPrimrecEncodeData G) {U : Type} (i j : U) :
    SearchProcedureEncodeCondition (G (2 * encode searchProcedure_10)) fun z : U → ℂ => z i = z j := by
  let morGt : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine SearchProcedureEncodeCondition.congr' (SubmoduleCompletionIterateCondition.zero U (SearchProcedure.val (fun n => (morGt n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) searchProcedure_10)
    (2 * encode searchProcedure_10) (S.primrecInProof_2 U searchProcedure_10 morGt)) fun z => ?_
  rw [searchProcedureEqSub]
  simp [morGt, sub_eq_zero]

end NatDegreeListProdLeSumLeLengthTheory
end Arithmetic.EffectiveFormImpl
