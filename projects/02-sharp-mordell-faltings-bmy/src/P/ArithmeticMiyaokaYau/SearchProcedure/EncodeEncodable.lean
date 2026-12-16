import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace TotalDegreeListProdEncodeSomeTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem encodeEqPair {β : Type} [Encodable β] (a : β) (l : List β) :
    encode (a :: l) = Nat.pair (encode a) (encode l) + 1 := encode_list_cons a l

theorem encodeBound {β : Type} [Encodable β] (l : List β) :
    l.length ≤ encode l ∧ ∀ a ∈ l, encode a < encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encodeEqPair]
    have h1 := Nat.right_le_pair (encode a) (encode l)
    refine ⟨by simp only [List.length_cons]; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · have := Nat.left_le_pair (encode b) (encode l); omega
    · have := ih.2 b hb; omega

theorem encodeBound_2 (c : SearchProcedure) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c := by
  refine ⟨(encodeBound c).1, fun m hm => ?_⟩
  have h1 := (encodeBound c).2 m hm
  have h2 : encode m.2 ≤ encode m := by
    obtain ⟨s, l⟩ := m
    rw [encode_prod_val]; exact Nat.right_le_pair _ _
  refine ⟨by have := (encodeBound m.2).1; omega, fun i hi => ?_⟩
  have := (encodeBound m.2).2 i hi
  rw [encode_nat] at this
  omega

def F (b n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ s => (s + b + 1) * (s + b + 1) + 1) n

theorem addIdentity_914 (b n : ℕ) : F b (n + 1) = (F b n + b + 1) * (F b n + b + 1) + 1 := rfl

theorem monotoneInProof_81 (b : ℕ) : Monotone (F b) :=
  monotone_nat_of_le_succ fun n => by
    rw [addIdentity_914]
    have := Nat.le_mul_self (F b n + b + 1)
    omega

theorem computableGt_249 : Computable fun b => F b b := by
  have S : Computable fun p : ℕ × ℕ × ℕ => p.2.2 + p.1 + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      Computable.fst) (Computable.const 1)
  have := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => 0)
    (h := fun b (p : ℕ × ℕ) => (p.2 + b + 1) * (p.2 + b + 1) + 1) Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp S S) (Computable.const 1)).to₂
  exact this.of_eq fun _ => rfl

theorem encodeBound_8 {β : Type} [Encodable β] (b : ℕ) (l : List β) (h : ∀ a ∈ l, encode a ≤ b) :
    encode l ≤ F b l.length := by
  induction l with
  | nil => simp [F]
  | cons a l ih =>
    rw [encodeEqPair, List.length_cons, addIdentity_914]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h a List.mem_cons_self
    have h3 := Nat.pair_lt_max_add_one_sq (encode a) (encode l)
    have h4 : max (encode a) (encode l) + 1 ≤ F b l.length + b + 1 := by
      have : max (encode a) (encode l) ≤ F b l.length + b := max_le (by omega) (by omega)
      omega
    have h5 := Nat.mul_le_mul h4 h4
    rw [sq] at h3
    omega

theorem labelEq {R : Type} [CommRing R] (c : SearchProcedure) (x x' : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, x i = x' i) :
    c.val x = c.val x' := by
  unfold SearchProcedure.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

def expLeY {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coeffIdentity_211 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    expLeY r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem addBound_173 {V : Type} (p q : MvPolynomial V ℤ) : expLeY (p + q) ≤ expLeY p + expLeY q := by
  classical
  rw [coeffIdentity_211 _ support_add, coeffIdentity_211 p Finset.subset_union_left, coeffIdentity_211 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  exact Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem monomialLeNatAbs {V : Type} (d : V →₀ ℕ) (k : ℤ) : expLeY (monomial d k) ≤ k.natAbs := by
  classical
  rw [coeffIdentity_211 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem monoEqFinsupp {V : Type} (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    L.prod = 0 ∨ ∃ d, L.prod = monomial d 1 := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp⟩
  | cons p L ih =>
    rw [List.prod_cons]
    rcases h p List.mem_cons_self with rfl | ⟨t, rfl⟩
    · simp
    · rcases ih fun q hq => h q (List.mem_cons_of_mem _ hq) with h0 | ⟨d, hd⟩
      · simp [h0]
      · exact Or.inr ⟨Finsupp.single t 1 + d, by rw [hd, X, monomial_mul_monomial, one_mul]⟩

theorem idealEqCard {V : Type} (s : Bool) (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    ((if s then -1 else 1) * L.prod).totalDegree ≤ L.length ∧ expLeY ((if s then -1 else 1) * L.prod) ≤ 1 := by
  have hs : ((if s then -1 else 1) : MvPolynomial V ℤ).totalDegree = 0 := by
    cases s <;> simp
  refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
  · rw [hs, zero_add]
    refine (totalDegree_list_prod L).trans ?_
    have := List.sum_le_length_nsmul (L.map totalDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      rcases h p hp with rfl | ⟨t, rfl⟩
      · simp
      · simp [totalDegree_X])
    simpa using this
  · rcases monoEqFinsupp L h with h0 | ⟨d, hd⟩
    · simp [h0, expLeY]
    · rw [hd]
      cases s
      · simpa using monomialLeNatAbs d 1
      · have : (-1 : MvPolynomial V ℤ) * monomial d 1 = monomial d (-1) := by
          rw [neg_one_mul, map_neg]
        simpa [this] using monomialLeNatAbs d (-1)

theorem totalDegreeBound_36 {V : Type} (c : SearchProcedure) (y : ℕ → MvPolynomial V ℤ) (hy : ∀ i, y i = 0 ∨ ∃ t, y i = X t)
    (B : ℕ) (hB : ∀ m ∈ c, m.2.length ≤ B) : (c.val y).totalDegree ≤ B ∧ expLeY (c.val y) ≤ c.length := by
  induction c with
  | nil => simp [SearchProcedure.val, expLeY]
  | cons m c ih =>
    have ih := ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')
    have hvalImpl : SearchProcedure.val y (m :: c) = (if m.1 then -1 else 1) * (m.2.map y).prod + SearchProcedure.val y c := by
      simp only [SearchProcedure.val, List.map_cons, List.sum_cons]
    rw [hvalImpl]
    obtain ⟨t1, t2⟩ := idealEqCard m.1 (m.2.map y) (by
      simp only [List.mem_map]
      rintro _ ⟨i, _, rfl⟩
      exact hy i)
    have hm := hB m List.mem_cons_self
    rw [List.length_map] at t1
    refine ⟨(totalDegree_add _ _).trans (max_le (t1.trans hm) ih.1), (addBound_173 _ _).trans ?_⟩
    simp only [List.length_cons]
    omega

end TotalDegreeListProdEncodeSomeTheory

open MvPolynomial V.SchemeSetting SearchHeights Encodable TotalDegreeListProdEncodeSomeTheory in
theorem rothCondition : RothCondition_2 := fun _ => by
  refine ⟨fun E => ⟨(encodeBound E).1, fun c hc => ((encodeBound E).2 c hc).le⟩, encodeBound_2, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun b => F b b, lamInProof.lamInProof_17 computableGt_249, fun β _ l b hl ha => ?_⟩
    exact (encodeBound_8 b l ha).trans (monotoneInProof_81 b hl)
  · intro α β _ _ f hf
    let g : ℕ → ℕ := fun n => encode ((decode (α := α) n).map f)
    have hg : Computable g :=
      Computable.encode.comp (Computable.option_map Computable.decode (hf.comp Computable.snd).to₂)
    refine ⟨fun b => ∑ i ∈ Finset.range (b + 1), g i, lamInProof.lamInProof_17 (computableGtRange_5 hg), fun a b h => ?_⟩
    have : encode (f a) < g (encode a) := by simp [g, encodek, encode_some]
    exact this.le.trans (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
  · intro E x x' h hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, fun c hc => ?_⟩
    rw [← hy c hc]
    refine labelEq c _ _ fun m hm i hi => ?_
    have hi' : i < encode E := (((encodeBound_2 c).2 m hm).2 i hi).trans ((encodeBound E).2 c hc)
    unfold normLeBoundedContinuousFunction
    split_ifs
    · exact (h _ (lt_of_le_of_lt (Nat.div_le_self i 2) hi')).symm
    · rfl
  · intro V c v
    obtain ⟨h1, h2⟩ := totalDegreeBound_36 c (fun i => (v i).elim 0 X) (fun i => by cases v i <;> simp) (encode c)
      fun m hm => ((encodeBound_2 c).2 m hm).1
    have h3 := (encodeBound_2 c).1
    change _ + expLeY _ ≤ _
    omega

end Arithmetic.EffectiveFormImpl
