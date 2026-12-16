module

public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

namespace othersInProof_2

private def arithmeticInProof_123 (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma getDIdentity_8 (n : ℕ) (e : List ℕ) (i : Fin n) : arithmeticInProof_123 n e i = e.getD i 0 := rfl

private lemma getDEqMonomial (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (arithmeticInProof_123 n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma aevalIdentityEqZero_15 (n : ℕ) : aevalIdentity_20 n [] = 0 := by simp [aevalIdentity_20]

private lemma aevalIdentityEqGetD (n : ℕ) (t : List ℕ × ℤ) (c : othersInProof_2) :
    aevalIdentity_20 n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + aevalIdentity_20 n c := by
  simp only [aevalIdentity_20, List.map_cons, List.sum_cons]

private lemma aevalIdentityEqMonomial_2 (n : ℕ) (t : List ℕ × ℤ) (c : othersInProof_2) :
    aevalIdentity_20 n (t :: c) = monomial (arithmeticInProof_123 n t.1) t.2 + aevalIdentity_20 n c := by
  rw [aevalIdentityEqGetD, getDEqMonomial]

private lemma aevalIdentityIdentity_106 (n : ℕ) (p q : othersInProof_2) :
    aevalIdentity_20 n (p ++ q) = aevalIdentity_20 n p + aevalIdentity_20 n q := by
  simp [aevalIdentity_20]

private lemma rangeIdentity_279 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma replicateIdentity_2 (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma takeEqGetD_2 (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma rangeMaxEqGetD (e f : List ℕ) (i : ℕ) :
    (rangeMax e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold rangeMax
  rw [rangeIdentity_279]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma rangeMaxEqAdd (n : ℕ) (e f : List ℕ) :
    arithmeticInProof_123 n (rangeMax e f) = arithmeticInProof_123 n e + arithmeticInProof_123 n f := by
  ext i
  rw [Finsupp.add_apply, getDIdentity_8, getDIdentity_8, getDIdentity_8, rangeMaxEqGetD]

private lemma replicateEqFinsupp (n i : ℕ) (hi : i < n) :
    arithmeticInProof_123 n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [getDIdentity_8, replicateIdentity_2, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma aevalIdentityIdentity_78 (n : ℕ) (p q : othersInProof_2) :
    (add p q).aevalIdentity_20 n = p.aevalIdentity_20 n + q.aevalIdentity_20 n :=
  aevalIdentityIdentity_106 n p q

private lemma aevalIdentityIdentity_139 (n : ℕ) (p : othersInProof_2) : (existsCharZeroIsAlgClosed p).aevalIdentity_20 n = -p.aevalIdentity_20 n := by
  induction p with
  | nil => simp [existsCharZeroIsAlgClosed, aevalIdentityEqZero_15]
  | cons t p ih =>
    have : existsCharZeroIsAlgClosed (t :: p) = (t.1, -t.2) :: existsCharZeroIsAlgClosed p := rfl
    rw [this, aevalIdentityEqMonomial_2, ih, aevalIdentityEqMonomial_2, neg_add, map_neg]

private lemma aevalIdentityIdentity_69 (n : ℕ) (p q : othersInProof_2) :
    (intermediateFieldGt p q).aevalIdentity_20 n = p.aevalIdentity_20 n - q.aevalIdentity_20 n := by
  rw [intermediateFieldGt, aevalIdentityIdentity_78, aevalIdentityIdentity_139, sub_eq_add_neg]

private lemma aevalIdentityEqMonomial (n : ℕ) (s : List ℕ × ℤ) (q : othersInProof_2) :
    aevalIdentity_20 n (q.map fun t => (rangeMax s.1 t.1, s.2 * t.2)) =
      monomial (arithmeticInProof_123 n s.1) s.2 * aevalIdentity_20 n q := by
  induction q with
  | nil => simp [aevalIdentityEqZero_15]
  | cons t q ih =>
    rw [List.map_cons, aevalIdentityEqMonomial_2, aevalIdentityEqMonomial_2, ih, mul_add, monomial_mul_monomial, rangeMaxEqAdd]

private lemma aevalIdentityIdentity_96 (n : ℕ) (p q : othersInProof_2) :
    (mul p q).aevalIdentity_20 n = p.aevalIdentity_20 n * q.aevalIdentity_20 n := by
  induction p with
  | nil => simp [mul, aevalIdentityEqZero_15]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, aevalIdentityIdentity_106, ← mul, ih, aevalIdentityEqMonomial, aevalIdentityEqMonomial_2, add_mul]

private lemma constIdentity_13 (n : ℕ) (a : ℤ) : (const a).aevalIdentity_20 n = C a := by
  simp [const, aevalIdentity_20]

private lemma aevalIdentityIdentity_79 (n : ℕ) (p : othersInProof_2) (k : ℕ) : (pow p k).aevalIdentity_20 n = p.aevalIdentity_20 n ^ k := by
  induction k with
  | zero => simp [pow, constIdentity_13]
  | succ k ih => rw [pow, aevalIdentityIdentity_96, ih, pow_succ']

private lemma aevalIdentityIdentity_68 (n i : ℕ) (hi : i < n) : (existsArithmeticAbelianHeights i).aevalIdentity_20 n = X ⟨i, hi⟩ := by
  rw [existsArithmeticAbelianHeights, aevalIdentityEqMonomial_2, aevalIdentityEqZero_15, add_zero, replicateEqFinsupp n i hi]
  rfl


private lemma rangeEqFinsupp (n i : ℕ) (hi : i < n) (e : List ℕ) :
    arithmeticInProof_123 n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      arithmeticInProof_123 n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [getDIdentity_8, rangeIdentity_279, Finsupp.tsub_apply, getDIdentity_8, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma aevalIdentityEqPolynomial (n i : ℕ) (hi : i < n) (p : othersInProof_2) :
    (othersInProof_2.evalGt_2 i p).aevalIdentity_20 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aevalIdentity_20 n) := by
  induction p with
  | nil => simp [othersInProof_2.evalGt_2, aevalIdentityEqZero_15]
  | cons t p ih =>
    rw [othersInProof_2.evalGt_2, List.map_cons, ← othersInProof_2.evalGt_2, aevalIdentityEqMonomial_2, aevalIdentityEqMonomial_2, map_add, ih,
      MvPolynomial.pderiv_monomial, rangeEqFinsupp n i hi]
    rfl

private lemma truncEqRename (n : ℕ) (p : othersInProof_2) :
    (trunc n p).aevalIdentity_20 (n + 1) = rename Fin.castSucc (p.aevalIdentity_20 n) := by
  induction p with
  | nil => simp [trunc, aevalIdentityEqZero_15]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, aevalIdentityEqGetD, aevalIdentityEqGetD, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [takeEqGetD_2, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma replicateEqMul (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := getDEqMonomial n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, replicateEqFinsupp n i hi, C_mul_X_eq_monomial]

private lemma lamIdentity_106 (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (evalLtTaylor lam).aevalIdentity_20 n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [evalLtTaylor, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold aevalIdentity_20
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact replicateEqMul _ _ l.2 _

private lemma lamEqAeval (n : ℕ) (lam : List ℤ) (p : othersInProof_2) (h : lam.length = n) :
    (flatMapTake n lam p).aevalIdentity_20 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aevalIdentity_20 (n + 1)) := by
  induction p with
  | nil => simp [flatMapTake, aevalIdentityEqZero_15]
  | cons t p ih =>
    rw [flatMapTake, List.flatMap_cons, aevalIdentityIdentity_106, ← flatMapTake, ih, aevalIdentityIdentity_96, aevalIdentityIdentity_79,
      lamIdentity_106 n lam h, aevalIdentityEqGetD, aevalIdentityEqZero_15, add_zero, aevalIdentityEqGetD, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [takeEqGetD_2, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma foldrEqAevalIdentity (n : ℕ) (l : List (othersInProof_2 × othersInProof_2)) :
    (foldrInProof l).aevalIdentity_20 n = (l.map fun x => x.1.aevalIdentity_20 n * x.2.aevalIdentity_20 n).sum := by
  induction l with
  | nil => simp [foldrInProof, aevalIdentityEqZero_15]
  | cons x l ih =>
    have : foldrInProof (x :: l) = add (mul x.1 x.2) (foldrInProof l) := rfl
    rw [this, aevalIdentityIdentity_78, aevalIdentityIdentity_96, ih, List.map_cons, List.sum_cons]


private lemma aevalIdentityIdentity_132 (n : ℕ) (t : List ℕ × ℤ) (c : othersInProof_2) (m : Fin n →₀ ℕ) :
    (aevalIdentity_20 n (t :: c)).coeff m = (if arithmeticInProof_123 n t.1 = m then t.2 else 0) + (aevalIdentity_20 n c).coeff m := by
  rw [aevalIdentityEqMonomial_2]
  simp [coeff_monomial]

private lemma rangeIff_28 (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      arithmeticInProof_123 n e = arithmeticInProof_123 n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, getDIdentity_8]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma filterRangeEqAevalIdentity (n : ℕ) (c : othersInProof_2) (e : List ℕ) :
    filterRange n c e = (aevalIdentity_20 n c).coeff (arithmeticInProof_123 n e) := by
  induction c with
  | nil => simp [filterRange, aevalIdentityEqZero_15]
  | cons t c ih =>
    rw [aevalIdentityIdentity_132, ← ih]
    unfold filterRange
    rw [List.filter_cons]
    by_cases h : arithmeticInProof_123 n t.1 = arithmeticInProof_123 n e
    · simp only [rangeIff_28, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [rangeIff_28, h, ↓reduceIte, zero_add]

private lemma mIdentity_8 (n : ℕ) (c : othersInProof_2) (m : Fin n →₀ ℕ)
    (h : (aevalIdentity_20 n c).coeff m ≠ 0) : ∃ t ∈ c, arithmeticInProof_123 n t.1 = m := by
  induction c with
  | nil => simp [aevalIdentityEqZero_15] at h
  | cons t c ih =>
    rw [aevalIdentityIdentity_132] at h
    by_cases ht : arithmeticInProof_123 n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma aevalIdentityIff_3 (n : ℕ) (p q : othersInProof_2) : allFilterRange n p q = true ↔ p.aevalIdentity_20 n = q.aevalIdentity_20 n := by
  unfold allFilterRange
  rw [List.all_eq_true]
  simp only [beq_iff_eq, filterRangeEqAevalIdentity]
  constructor
  · intro h
    ext m
    by_contra hNeInProof
    have aMemB : (aevalIdentity_20 n p).coeff m ≠ 0 ∨ (aevalIdentity_20 n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hNeInProof (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, arithmeticInProof_123 n t.1 = m := by
      rcases aMemB with h1 | h1
      · obtain ⟨t, ht, e⟩ := mIdentity_8 n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := mIdentity_8 n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact hNeInProof (h t ht)
  · intro h t _
    rw [h]

private lemma trueIdentity (n : ℕ) (ok : ℕ → Bool) (p : othersInProof_2) (h : allRange n ok p = true) :
    ∀ v ∈ (p.aevalIdentity_20 n).vars, ok v = true := by
  intro v hvImpl
  rw [mem_vars_iff_mem_support] at hvImpl
  obtain ⟨d, hd, hValuationPolynomial⟩ := hvImpl
  obtain ⟨t, ht, rfl⟩ := mIdentity_8 n p d (mem_support_iff.1 hd)
  unfold allRange at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, getDIdentity_8] at hValuationPolynomial
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right hValuationPolynomial

private lemma aevalIdentityLtD (n : ℕ) (i : Fin n) (d : ℕ) (p : othersInProof_2) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.aevalIdentity_20 n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mIdentity_8 n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma takeEqGetD (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma aevalIdentityLeSize (n : ℕ) (p : othersInProof_2) :
    (p.aevalIdentity_20 n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mIdentity_8 n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [getDIdentity_8]
  rw [← takeEqGetD]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma aevalIdentityCoeff_2 (n : ℕ) (p : othersInProof_2) (a : Fin n →₀ ℕ) :
    |(p.aevalIdentity_20 n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [aevalIdentityEqZero_15, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [aevalIdentityIdentity_132, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if arithmeticInProof_123 n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if arithmeticInProof_123 n t.1 = a then t.2 else 0) ((aevalIdentity_20 n p).coeff a)
    linarith

end othersInProof_2

open othersInProof_2 in
theorem constIdentityLam : AevalIdentityCondition_4 :=
  ⟨aevalIdentityIdentity_78, aevalIdentityIdentity_69, aevalIdentityIdentity_96, aevalIdentityIdentity_79, constIdentity_13, aevalIdentityIdentity_68, aevalIdentityEqPolynomial,
    fun n lam p h => lamEqAeval n lam p h, truncEqRename, foldrEqAevalIdentity, aevalIdentityIff_3,
    trueIdentity, fun n p => ⟨aevalIdentityLeSize n p, aevalIdentityCoeff_2 n p⟩,
    fun n i d p hd h => aevalIdentityLtD n i d p hd h⟩

end Arithmetic.AbelianHeights
