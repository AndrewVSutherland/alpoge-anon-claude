import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace EncodeNatEncodeTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem mulIdentity_58 (x z : ℕ → ℂ) (k : ℕ) : normLeBoundedContinuousFunction x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold normLeBoundedContinuousFunction; simp only [h, ite_true]; congr 1; omega

theorem addIdentity_38 (x z : ℕ → ℂ) (k : ℕ) : normLeBoundedContinuousFunction x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold normLeBoundedContinuousFunction; simp only [h, ite_false]; congr 1; omega

theorem addIdentity_179 (w : ℕ → ℂ) (j : ℕ) : normLeBoundedContinuousFunction (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold normLeBoundedContinuousFunction; simp only [h, ite_true]; congr 1; omega
  · unfold normLeBoundedContinuousFunction; simp only [h, ite_false]; congr 1; omega

theorem encodeInProof_2 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R)
    (e : ∀ a x, S a x ↔ R a x) : ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem searchProcedureGt_4 : ComputableEncodeBoundCondition fun (E : List SearchProcedure) x => ArithmeticSearchHeightsCondition E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem searchProcedureIff_3 (C : NumberFieldMvPolynomialCondition_6) :
    ∃ N : List SearchProcedure → List SearchProcedure, Computable N ∧ ∀ E x, ¬ArithmeticSearchHeightsCondition E x ↔ ArithmeticSearchHeightsCondition (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List SearchProcedure) (fun E x => ArithmeticSearchHeightsCondition E x) searchProcedureGt_4
  exact ⟨N, hN, h⟩

theorem mvPolynomialIff_18 (T : BallEtaleSizedIteratesData) : ∃ Z : SearchProcedure → List SearchProcedure, Computable Z ∧
    ∀ c x, aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ ArithmeticSearchHeightsCondition (Z c) x := by
  obtain ⟨Z, hZImpl, h⟩ := (T.parInProof_3.zero (p := fun c : SearchProcedure => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, hZImpl, h⟩

def RangeGetDCondition (L : List (List SearchProcedure)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, ArithmeticSearchHeightsCondition (L.getD k []) fun i => x (Nat.pair k i)

theorem searchProcedureIff (T : BallEtaleSizedIteratesData) :
    ∃ A : List (List SearchProcedure) → List SearchProcedure, Computable A ∧ ∀ L x, RangeGetDCondition L x ↔ ArithmeticSearchHeightsCondition (A L) x := by
  have h1 := T.parInProof_3.comp (α := List (List SearchProcedure) × ℕ) (β := List SearchProcedure) (R := fun E x => ArithmeticSearchHeightsCondition E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) searchProcedureGt_4
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.parInProof_3.all (l := fun L : List (List SearchProcedure) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev SearchProcedureCarrier_4 : Type := List SearchProcedure × List (Option (Bool × ℕ))

def getDElim_2 (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def getDElim (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def mvPolynomialInProof_95 (a : SearchProcedureCarrier_4) (x : ℕ → ℂ) : Prop := ∃ z, ArithmeticSearchHeightsCondition a.1 fun i => getDElim a.2 x z i

theorem primrecGtGetDElim : Primrec fun q : SearchProcedureCarrier_4 × ℕ => getDElim_2 q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : SearchProcedureCarrier_4 × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold getDElim_2
  cases q.1.2.getD q.2 none <;> rfl

theorem getDElimIdentity (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    normLeBoundedContinuousFunction x z (getDElim_2 s i) = getDElim s x (fun k => z (k + 1)) i := by
  unfold getDElim_2 getDElim
  cases s.getD i none with
  | none => simpa using (addIdentity_38 x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact mulIdentity_58 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact addIdentity_38 x z (k + 1)

theorem mvPolynomialIffGetDElim (a : SearchProcedureCarrier_4) (x : ℕ → ℂ) :
    mvPolynomialInProof_95 a x ↔ ∃ z, (ArithmeticSearchHeightsCondition a.1 fun i => normLeBoundedContinuousFunction x z (getDElim_2 a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨logGtRec 0 z, (congrArg (ArithmeticSearchHeightsCondition a.1) (funext (getDElimIdentity a.2 x (logGtRec 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (ArithmeticSearchHeightsCondition a.1) (funext (getDElimIdentity a.2 x z h0))).mp hz⟩

theorem searchProcedureIff_2 (T : BallEtaleSizedIteratesData) : ∃ U : SearchProcedureCarrier_4 → List SearchProcedure, Computable U ∧ ∀ a x, mvPolynomialInProof_95 a x ↔ ArithmeticSearchHeightsCondition (U a) x := by
  have h1 : ComputableEncodeBoundCondition fun (a : SearchProcedureCarrier_4) (w : ℕ → ℂ) => ArithmeticSearchHeightsCondition a.1 fun i => w (getDElim_2 a.2 i) :=
    T.parInProof_3.comp (R := fun E x => ArithmeticSearchHeightsCondition E x) (f := fun a : SearchProcedureCarrier_4 => a.1)
      (v := fun q : SearchProcedureCarrier_4 × ℕ => getDElim_2 q.1.2 q.2) searchProcedureGt_4 Computable.fst primrecGtGetDElim.to_comp
  have h2 : ComputableEncodeBoundCondition fun (a : SearchProcedureCarrier_4) (w : ℕ → ℂ) => w 1 = 0 :=
    encodeInProof_2 (T.parInProof_3.zero (p := fun _ : SearchProcedureCarrier_4 => (X 1 : MvPolynomial ℕ ℤ))
      (T.parInProof_18.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.parInProof_3.ex (R := fun (a : SearchProcedureCarrier_4) (x z : ℕ → ℂ) => (ArithmeticSearchHeightsCondition a.1 fun i => normLeBoundedContinuousFunction x z (getDElim_2 a.2 i)) ∧ z 0 = 0)
    (encodeInProof_2 (T.parInProof_3.and h1 h2) fun a w => by simp [addIdentity_179])
  obtain ⟨U, hU, h⟩ := encodeInProof_2 h3 (S := mvPolynomialInProof_95) fun a x => mvPolynomialIffGetDElim a x
  exact ⟨U, hU, h⟩

theorem genIff (S : AddSubmonoidCoeffCondition) {E : List SearchProcedure} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    ArithmeticSearchHeightsCondition E x ↔ ArithmeticSearchHeightsCondition E x' :=
  ⟨S.isOpenMemTarget E x x' h, S.isOpenMemTarget E x' x fun i hi => (h i hi).symm⟩

theorem ofFnIdentity_3 {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem encodeBound_6 {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem encodeLeOne (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem encodeLePow (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := encodeBound_6 t.1 t.2
    have h2 := encodeLeOne t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def expLeY {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coeffIdentity_211 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    expLeY r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem addBound_173 {V : Type} (p q : MvPolynomial V ℤ) : expLeY (p + q) ≤ expLeY p + expLeY q := by
  classical
  rw [coeffIdentity_211 _ support_add, coeffIdentity_211 p Finset.subset_union_left, coeffIdentity_211 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem monomialLeNatAbs {V : Type} (d : V →₀ ℕ) (k : ℤ) : expLeY (monomial d k) ≤ k.natAbs := by
  classical
  rw [coeffIdentity_211 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem renameBound_2 {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : expLeY (rename φ p) ≤ expLeY p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) addBound_173 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact monomialLeNatAbs _ _

theorem supportLeTotalDegree {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem supportBound_24 {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ expLeY p := by
  rw [Finset.card_eq_sum_ones, expLeY]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem varsLeTotalDegree {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ expLeY p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (supportLeTotalDegree d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ expLeY p * p.totalDegree := Nat.mul_le_mul_right _ (supportBound_24 p)

end EncodeNatEncodeTheory
end Arithmetic.EffectiveFormImpl
