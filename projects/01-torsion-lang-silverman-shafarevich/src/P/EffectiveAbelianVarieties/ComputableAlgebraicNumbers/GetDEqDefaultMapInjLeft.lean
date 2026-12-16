import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.EffectiveForm

namespace ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory

open affineHeightIdeal Polynomial

theorem rangeIdentity_87 {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List AlgebraicNumbers) (z : AlgebraicNumbers) : AlgebraicNumbers :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def mNePolynomial {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem coeffEqGetD {R : Type} [Semiring R] (f : List R) (i : ℕ) : (mNePolynomial f).coeff i = f.getD i 0 := by
  simp only [mNePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem natDegreeLeSub_2 {R : Type} [Semiring R] (f : List R) : (mNePolynomial f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeffEqGetD, List.getD_eq_default _ _ (by omega)]

theorem iffNotIffNotNotNot {R : Type} [Semiring R] {f : List R} : mNePolynomial f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← coeffEqGetD, h, coeff_zero]
  · intro h
    ext i
    rw [coeffEqGetD, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem evalEqRange (f : List AlgebraicNumbers) (z : AlgebraicNumbers) : (mNePolynomial f).eval z = ev f z := by
  simp only [mNePolynomial, ev, eval_finsetSum, eval_monomial, rangeIdentity_87]

theorem prodIdentity_48 (c : AlgebraicNumbers) (L : List AlgebraicNumbers) (z : AlgebraicNumbers) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem iffProdNatDegree {f L : List AlgebraicNumbers} {c : AlgebraicNumbers} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : AlgebraicNumbers) - w).prod)
    (z : AlgebraicNumbers) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : mNePolynomial f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : AlgebraicNumbers)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (mNePolynomial f) (C c * (L.map fun w => X - C w).prod)
      have := natDegreeLeSub_2 f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [evalEqRange, prodIdentity_48]
      exact h i (by simpa using hi)
  rw [← evalEqRange, this, prodIdentity_48]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem hNeIsHomogeneous {f : List AlgebraicNumbers} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : AlgebraicNumbers × List AlgebraicNumbers, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgebraicNumbers) - w).prod := by
  have h0 := iffNotIffNotNotNot.2 hf
  refine ⟨((mNePolynomial f).leadingCoeff, (mNePolynomial f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (mNePolynomial f)
    have := natDegreeLeSub_2 f
    simp only [Multiset.length_toList]
    omega
  · rw [← evalEqRange, (IsAlgClosed.splits (mNePolynomial f)).eval_eq_prod_roots]
    simp

variable [Primcodable AlgebraicNumbers]

@[fun_prop] theorem depEqEval [PrimcodableAlgebraicNumbersClass] {A : Type} [Primcodable A] {f : A → List AlgebraicNumbers} {z : A → AlgebraicNumbers}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem existsAlgebraicNumbersComputable [PrimcodableAlgebraicNumbersClass] : ∃ R : List AlgebraicNumbers → List AlgebraicNumbers, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := matrixIdentity_54 (r := fun (f : List AlgebraicNumbers) (x : AlgebraicNumbers × List AlgebraicNumbers) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgebraicNumbers) - w).prod)
    (computablePredInProof (computablePredGt_4 (r := fun _ (a : AlgebraicNumbers) => a ≠ 0) (computablePredIdentity (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computablePredGt_2 (computablePredIdentity (by fun_prop) (by fun_prop)).not (computablePredGt_2 (idealBound (by fun_prop) (by fun_prop))
        (computablePredGt_3 (r := fun (y : List AlgebraicNumbers × AlgebraicNumbers × List AlgebraicNumbers) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : AlgebraicNumbers) - w).prod)
          (computablePredIdentity (by fun_prop) (by fun_prop)) (computableGtRange (f := fun y : List AlgebraicNumbers × AlgebraicNumbers × List AlgebraicNumbers => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := hNeIsHomogeneous hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    iffProdNatDegree (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable AlgebraicNumbers] in
theorem mvPolynomialEqRange_2 (f : List ℤ) (z : AlgebraicNumbers) : aeval z (mNePolynomial f) = ev (f.map fun a : ℤ => (a : AlgebraicNumbers)) z := by
  simp only [mNePolynomial, ev, map_sum, aeval_monomial, rangeIdentity_87, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable AlgebraicNumbers] in
theorem algebraicNumbersIff_4 {b : ℕ} {z : AlgebraicNumbers} : z ∈ ElimExpCondition b ↔ ∃ f ∈ flatMapInProof (PrImpl.computableGt_9 b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : AlgebraicNumbers)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : mNePolynomial ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [coeffEqGetD]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, flatMapIff.2 ⟨by simp, ?_⟩,
      iffNotIffNotNotNot.1 (by rwa [hg]), by rw [← mvPolynomialEqRange_2, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact PrImpl.computableGtIffNatAbs.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := flatMapIff.1 hf
    refine ⟨mNePolynomial f, iffNotIffNotNotNot.2 h0, (natDegreeLeSub_2 f).trans (by omega), fun i => ?_,
      by rw [mvPolynomialEqRange_2, h3]⟩
    rw [coeffEqGetD]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact PrImpl.computableGtIffNatAbs.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable AlgebraicNumbers] in
theorem encEqA (z : AlgebraicNumbers) : ∃ b, z ∈ ElimExpCondition b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable AlgebraicNumbers] in
theorem existsNilCons_2 (xs : List AlgebraicNumbers) : ∃ b, ∀ z ∈ xs, z ∈ ElimExpCondition b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := encEqA x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact subalgebraMatrixSubset (le_max_right _ _) hb'
    · exact subalgebraMatrixSubset (le_max_left _ _) (hb z hz)

omit [Primcodable AlgebraicNumbers] in
theorem fixedIff (g : AlgebraicNumbers → AlgebraicNumbers) (fixed xs spanUniv_3 : List AlgebraicNumbers) :
    (fixed ++ xs).map g = fixed ++ spanUniv_3 ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = spanUniv_3 := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable AlgebraicNumbers] in
theorem zIdentity_34 {α z : AlgebraicNumbers} : z ∈ gen α ↔ ∀ g : RingAut AlgebraicNumbers, g α = α → g z = z := by
  refine ⟨fun h g hg => genIff_2.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory
