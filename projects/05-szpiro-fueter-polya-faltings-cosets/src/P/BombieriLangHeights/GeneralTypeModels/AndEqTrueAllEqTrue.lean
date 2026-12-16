module

public import P.BombieriLangHeights.GeneralTypeModels.HspanFinrankFactorial

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Encodable Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting.LengthLeEncodeMemZipIdxIffGetElemTheory

private lemma exists_etaleChart (hL : SearchProcedureMvPolynomialCondition) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : SearchProcedureCarrier_3)
    (hC : C.cNePolynomial a (a + n) = true) (hclImpl : ∀ q ∈ C.searchProcedure_2, SearchProcedure.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : EtaleChart y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.rangeEqTop, A.x i = x' t) ∧
      (∀ i, Bounded E (A.ρ i)) ∧ Bounded (hspanFinrankFactorial E) A.inv := by
  classical
  obtain ⟨U, V, R, submoduleResidueField, T⟩ := C
  have hsh := hC
  simp only [SearchProcedureCarrier_3.cNePolynomial, SearchProcedureCarrier_3.rangeEqTop, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, hClosureMembership⟩, hT⟩, submoduleSpanInProof_54⟩, aevalInProof_82⟩, hEncode_3⟩, hExpIdentity_3⟩ := hsh
  have hUn : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (submoduleSpanInProof_54 t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (submoduleSpanInProof_54 _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (submoduleSpanInProof_54 _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have hrgImpl : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with hknImpl | hknImpl
      · exact ⟨.inr (.inl ⟨k, hknImpl⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have hcode : ∀ p : SearchProcedure, p.allContains a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => hrgImpl i (allContainsIff.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have hzInProof : encode V ≤ E :=
    (encodeBound_5 (V, R, submoduleResidueField, T)).trans ((encodeBound_4 (U, V, R, submoduleResidueField, T)).trans hE)
  have hRE : encode R ≤ E := (encodeBound_5 (R, submoduleResidueField, T)).trans ((encodeBound_4 (V, R, submoduleResidueField, T)).trans
    ((encodeBound_4 (U, V, R, submoduleResidueField, T)).trans hE))
  have hEncodeEqEncodeBound_2 : encode submoduleResidueField ≤ E := (encodeBound_5 (submoduleResidueField, T)).trans ((encodeBound_4 (R, submoduleResidueField, T)).trans
    ((encodeBound_4 (V, R, submoduleResidueField, T)).trans ((encodeBound_4 (U, V, R, submoduleResidueField, T)).trans hE)))
  have hNsmulMemIdentity : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((submoduleResidueField.getD c []).getD l []).allContains a (U ++ V) = true ∧
      encode ((submoduleResidueField.getD c []).getD l []) ≤ E := by
    intro c l
    rcases getDEqD submoduleResidueField [] c with hc | hc
    · rcases getDEqD (submoduleResidueField.getD c []) [] l with hl | hl
      · exact ⟨hEncode_3 _ hc _ hl, (encodeBound_3 hl).trans ((encodeBound_3 hc).trans hEncodeEqEncodeBound_2)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    SearchProcedure.val (mvPolynomialInProof_611 e) (R.getD r [])
  let submoduleInProof_31 : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => SearchProcedure.val (mvPolynomialInProof_611 e) ((submoduleResidueField.getD c []).getD l [])
  have hderImpl : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : SearchProcedure), p.allContains a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (SearchProcedure.val (mvPolynomialInProof_611 e) p)) =
        SearchProcedure.val x' (p.tendstoBound (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      renameEqSearchProcedure e p (hcode p hp), searchProcedureTendstoBound hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, hUn]
  have argumentInProof_8 : (Matrix.of fun r l : Fin V.length =>
        SearchProcedure.val x' ((R.getD r []).tendstoBound ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => SearchProcedure.val x' ((submoduleResidueField.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < submoduleResidueField.length := by have := c.isLt; omega
    have hm : (SearchProcedure.inlIdentity_2 (V.map fun l => R[r].tendstoBound l) submoduleResidueField[c]).intermediateFieldGt
        (if (r : ℕ) = c then [(false, [])] else []) ∈ SearchProcedureCarrier_3.searchProcedure_2 (U, V, R, submoduleResidueField, T) := by
      simp only [SearchProcedureCarrier_3.searchProcedure_2, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), zipIdxMembership hr, (submoduleResidueField[c], c), zipIdxMembership hc, rfl⟩)
    have h := hclImpl _ hm
    rw [valuationBound_11 hL, sub_eq_zero, searchProcedureEqRange hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : SearchProcedure.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [SearchProcedure.val]
      · have hMonoIdentity_12 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, hMonoIdentity_12, searchProcedureEqZero]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].tendstoBound l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, submoduleInProof_31.det, ?_, ?_, ?_, ?_⟩ : EtaleChart y n),
    (length_le_encode V).trans hzInProof, fun i => ⟨_, hgen i, rfl⟩,
    fun r => boundedDegreeSearchProcedure e ((encodeBound_3 (hNsmulMemIdentity r)).trans hRE), ?_⟩
  · intro t h0
    have := addEqOne_13 (U, V, R, submoduleResidueField, T) hclImpl (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (aevalEqSearchProcedure e _ (hcode _ (aevalInProof_82 _ (hNsmulMemIdentity r))) x').trans
      (hclImpl _ (by
        simp only [SearchProcedureCarrier_3.searchProcedure_2, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (hNsmulMemIdentity r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix submoduleInProof_31 =
        Matrix.of fun l c : Fin V.length => SearchProcedure.val x' ((submoduleResidueField.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, submoduleInProof_31]
      exact aevalEqSearchProcedure e _ (hcode _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          SearchProcedure.val x' ((R.getD r []).tendstoBound ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact hderImpl _ _ (aevalInProof_82 _ (hNsmulMemIdentity r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, argumentInProof_8, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := hExpIdentity_3 _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        SearchProcedureCarrier_3.searchProcedure_2 (U, V, R, submoduleResidueField, T) := by
      simp only [SearchProcedureCarrier_3.searchProcedure_2, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), zipIdxMembership ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [SearchProcedure.val] using hclImpl _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := hrgImpl j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have hNeInProof : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := addEqOne_13 (U, V, R, submoduleResidueField, T) hclImpl h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff hNeInProof]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := detLeSupportHouse submoduleInProof_31 (D := E) (B := E)
      (fun l c => (searchProcedureLeSupportCoeff e (hM c l).2).1)
      (fun l c => (searchProcedureLeSupportCoeff e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := mulLeFactorial_2 ((length_le_encode V).trans hzInProof)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma etaleChartLeEncode (hL : SearchProcedureMvPolynomialCondition) {a n : ℕ} (P : SearchProcedureCarrier_2) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : SearchProcedure.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ hspanFinrankFactorial (encode P), ∃ A : Fin J → EtaleChart (fun i : Fin a => x i) n,
      ValuationSubringGenCondition A ∧ ∀ j, (A j).s ≤ hspanFinrankFactorial (encode P) ∧
        (∀ i, QuotOfSize (hspanFinrankFactorial (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, Bounded (hspanFinrankFactorial (encode P)) ((A j).ρ i)) ∧
        Bounded (hspanFinrankFactorial (encode P)) (A j).inv := by
  classical
  have hsh := hP
  simp only [SearchProcedureCarrier_2.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hsh
  obtain ⟨⟨⟨⟨⟨⟨hIsUnitEqBy, hD⟩, hCLeH_2⟩, hlen⟩, hCV⟩, hEncode_2⟩, hQ⟩ := hsh
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => SearchProcedure.val x d.2 / SearchProcedure.val x d.1).getD 0
  have hIteEqLeftIdentity : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have hDne : ∀ d ∈ P.2.1, SearchProcedure.val x d.1 ≠ 0 := fun d hd =>
    valuationNeZero hL hx (aStrictBound_2 (allContainsIff_2.1 (hD d hd).1).1) (allContainsIff_2.1 (hD d hd).1).2
  have hcongrImpl : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → SearchProcedure.val x' p = SearchProcedure.val x p :=
    fun p hp => labelEq fun m hm i hi => hIteEqLeftIdentity i (by have := hp m hm i hi; omega)
  have hlowImpl : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, SearchProcedure.val x' q = 0 := by
    intro q hq
    simp only [SearchProcedureCarrier_2.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [hcongrImpl _ (aStrictBound_2 hIsUnitEqBy)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = SearchProcedure.val x d.2 / SearchProcedure.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have hvImpl : SearchProcedure.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [SearchProcedure.val]
      rw [valuationBound_11 hL, algebraMapInProof_2 hL, hvImpl, hxi, hcongrImpl _ (aStrictBound_2 (hD d hdm).2),
        hcongrImpl _ (hlowImpl _ (aStrictBound_2 (allContainsIff_2.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (hDne d hdm), sub_self]
  have hclImpl : ∀ q ∈ P.searchProcedure_2, SearchProcedure.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := zipMembership hEncode_2 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := searchProcedureEqZero_3 hL x' hz
    rw [valuationBound_11 hL, algebraMapInProof_2 hL, searchProcedureEqZero_2 hL x' _ _ heq, sub_zero] at h1
    have hNeInProof : SearchProcedure.val x' r.1 ≠ 0 := by
      rw [hcongrImpl _ (hlowImpl _ (aStrictBound_2 (allContainsIff_2.1 hs).1))]
      exact valuationNeZero hL hx (aStrictBound_2 (allContainsIff_2.1 hs).1) (allContainsIff_2.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left hNeInProof
  have hSearchProcedureIdentity : ∀ C ∈ P.2.2.1, ∀ q ∈ C.searchProcedure_2, SearchProcedure.val x' q = 0 := fun C hC q hq =>
    hclImpl q (by
      simp only [SearchProcedureCarrier_2.searchProcedure_2, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have htop' : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => hIteEqLeftIdentity i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have hEncodeIdentity : encode P.2.2.1 ≤ E :=
    (encodeBound_5 _).trans ((encodeBound_4 _).trans (encodeBound_4 P))
  have hEncodeEqEncodeBound : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (encodeBound_3 hC).trans hEncodeIdentity
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.rangeEqTop, N < t := fun C hC t ht => by
    have h := hCLeH_2 C hC
    simp only [SearchProcedureCarrier_3.cNePolynomial, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → QuotOfSize E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => SearchProcedure.val x d.2 / SearchProcedure.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have hSubmoduleIdentity_3 : encode d ≤ E :=
        (encodeBound_3 hdm).trans ((encodeBound_5 _).trans (encodeBound_4 P))
      have hr : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := hlowImpl _ (aStrictBound_2 (allContainsIff_2.1 (hD d hdm).1).1)
      have h2 := aStrictBound_2 (hD d hdm).2
      refine ⟨SearchProcedure.val (mvPolynomialInProof_611 Fin.val) d.2, SearchProcedure.val (mvPolynomialInProof_611 Fin.val) d.1,
        boundedDegreeSearchProcedure _ ((encodeBound_4 d).trans hSubmoduleIdentity_3),
        boundedDegreeSearchProcedure _ ((encodeBound_5 d).trans hSubmoduleIdentity_3), ?_, ?_⟩
      · rw [aevalEqSearchProcedure _ _ (hr _ h1) x]
        exact hDne d hdm
      · rw [aevalEqSearchProcedure _ _ (hr _ h1) x, aevalEqSearchProcedure _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (hDne d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : EtaleChart (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).rangeEqTop, A.x i = x' t) ∧ (∀ i, Bounded E (A.ρ i)) ∧
      Bounded (hspanFinrankFactorial E) A.inv := fun j =>
    exists_etaleChart hL x' _ (fun i => hIteEqLeftIdentity i (by have := i.isLt; omega)) _
      (hCLeH_2 _ (List.getElem_mem _)) (hSearchProcedureIdentity _ (List.getElem_mem _)) htop'
      (hEncodeEqEncodeBound _ (List.getElem_mem _))
  choose A hAs hAx hMulEqMulLeMul_3 hMulEqMatrix_2 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (hEncodeIdentity.trans (eBound_7 E)), A, ?_,
    fun j => ⟨(hAs j).trans (eBound_7 E), fun i => ?_,
      fun i => boundedDegree (eBound_7 E) (hMulEqMulLeMul_3 j i), hMulEqMatrix_2 j⟩⟩
  · intro O hO
    by_contra hno
    have hValuationEqNotLt : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have hUnivGtGood : ∀ l ∈ P.2.2.1.map (fun C => C.rangeEqTop.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := hValuationEqNotLt ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        addEqOne_13 _ (hSearchProcedureIdentity _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, hFinrankLtLog⟩ := sectionsInProof _ _ hUnivGtGood
    obtain ⟨comapIffValuation, hcvImpl⟩ := zipMembership hlen hch
    obtain ⟨⟨hscImpl, hus⟩, hmonImpl⟩ := hCV _ hcvImpl
    have hOfMemZipIdentity : comapIffValuation ∈ P.2.2.2.1 := (List.of_mem_zip hcvImpl).1
    have hvalImpl : SearchProcedure.val x' comapIffValuation.1 = SearchProcedure.val x' comapIffValuation.2 := by
      rw [← sub_eq_zero, ← valuationBound_11 hL]
      exact hclImpl _ (by
        simp only [SearchProcedureCarrier_2.searchProcedure_2, List.mem_append, List.mem_map]
        exact Or.inr ⟨comapIffValuation, hOfMemZipIdentity, rfl⟩)
    have finsuppSingle_53 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [hIteEqLeftIdentity i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (SearchProcedure.val x' comapIffValuation.2) < 1 := by
      refine valuationLtOne_67 O x' comapIffValuation.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases allContainsIff.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (finsuppSingle_53 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := hFinrankLtLog i h
          exact (valuationLtOne_89 O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := hmonImpl m hm
        refine ⟨i, hi, ?_⟩
        rcases allContainsIff.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := hFinrankLtLog i h
          exact valuationLtOne_89 O hu1 hu2
    have hVarsSubsetUniv : ∀ m ∈ comapIffValuation.1, ∀ i ∈ m.2, i < a := aStrictBound_2 (allContainsIff_2.1 hscImpl).1
    have hS : SearchProcedure.val x' comapIffValuation.1 ∈ gen (fun i : Fin a => x i) := aevalAevalMemGen _ fun m hm i hi => by
      rw [hIteEqLeftIdentity i (by have := hVarsSubsetUniv m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, hVarsSubsetUniv m hm i hi⟩, rfl⟩
    have hNeInProof : SearchProcedure.val x' comapIffValuation.1 ≠ 0 := by
      have hN' : ∀ m ∈ comapIffValuation.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := hVarsSubsetUniv m hm i hi; omega
      rw [hcongrImpl _ (hlowImpl _ hN')]
      exact valuationNeZero hL hx hN' (allContainsIff_2.1 hscImpl).2
    have hinv : O.valuation (SearchProcedure.val x' comapIffValuation.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (SearchProcedure.val x' comapIffValuation.1 * (SearchProcedure.val x' comapIffValuation.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (SearchProcedure.val x' comapIffValuation.1) * O.valuation (SearchProcedure.val x' comapIffValuation.1)⁻¹
          ≤ O.valuation (SearchProcedure.val x' comapIffValuation.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, hvalImpl]; exact hlt
    rw [mul_inv_cancel₀ hNeInProof, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact explicitInequalities_4 (eBound_7 E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem andEqTrueAllEqTrue : LiftDualConditionCondition_10 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [searchProcedureFoldr, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hprodImpl, hallImpl⟩ := hc
  have h0 := searchProcedureEqZero_3 hL x hprodImpl
  rw [valuationBound_11 hL, hw, zero_sub, neg_eq_zero, searchProcedureIdentity_4 hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, hJImpl, A, hA, hJNotMemA⟩ := etaleChartLeEncode hL P (hallImpl P hPc) x hx hP0 htop
  have hg : hspanFinrankFactorial (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, hbig⟩, hlift⟩ := hG
    have hself : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (hbig b))
    have hitImpl : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (hself _)
    have hP : encode P ≤ encode c := encodeBound_3 hPc
    refine le_trans ?_ ((hitImpl 97).trans (hlift _))
    change hspanFinrankFactorial (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc hspanFinrankFactorial (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (hbig _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := hbig _
  intro g
  exact ⟨J, hJImpl.trans hg, A, hA, fun j => ⟨(hJNotMemA j).1.trans hg, fun i => explicitInequalities_4 hg ((hJNotMemA j).2.1 i),
    fun i => boundedDegree hg ((hJNotMemA j).2.2.1 i), boundedDegree hg (hJNotMemA j).2.2.2⟩⟩

end Arithmetic.V.SchemeSetting
