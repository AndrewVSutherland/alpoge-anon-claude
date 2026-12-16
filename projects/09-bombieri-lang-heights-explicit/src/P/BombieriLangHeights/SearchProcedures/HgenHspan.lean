import P.BombieriLangHeights.SearchProcedures.AevalIdentity

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting

namespace GetDCondition_3

theorem ofFnIdentity_4 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ofFnEqD {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem ofFnEqMatrixGt : (fun l => (List.ofFn (arithmeticSchemeSetting N η T)).getD l 0) = matrixGt_3 N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [ofFnIdentity_4 _ _ h, matrixGtIdentity_8 N η T h]
  · rw [ofFnEqD _ _ h, matrixGt_3, valueEqZero_362 _ _ h]

theorem polynomialIdentity_6 {σ : Type} (v : σ → intermediateFieldRatFunc N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : intermediateFieldRatFunc N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  mvPolynomialIdentity_7 (intermediateFieldRatFunc N η).val.toRingHom v P

end GetDCondition_3

open GetDCondition_3 in
theorem hgenHspan : GetDCondition_3 := by
  intro extInProof_5 hbal conjInProof_2 N T Q η hTne hT hgen hQ hgen'
  have hB := isTranscendenceBasisInProof_18 extInProof_5 hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, hIdealIdentity_36⟩ := hbal (intermediateFieldRatFunc N η) T.length (arithmeticSchemeSetting N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, hspanImpl⟩ := conjInProof_2 (intermediateFieldRatFunc N η) T.length N δ
    (fun i : Fin N => intermediateFieldSubsetAdjoin N η i) (List.length_pos_iff.mpr hTne) (intermediateFieldEqTop_17 N η) hgen'
  have hbasisInr : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have hHbasisInrIdentity := (hbal (intermediateFieldRatFunc N η) T.length _ hbasisInr).2
  obtain ⟨D, hD, hP⟩ := polynomialNeNum extInProof_5 hT hQ x
  choose P hP using hP
  obtain ⟨Dc, hDrestrict⟩ := encIdentity extInProof_5 D
  choose idealInProof_3 hPc using fun j => encIdentity extInProof_5 (P j)
  choose subalgebraInProof_29 hEcImpl using fun j => hIdealIdentity_36 (x j)
  simp only [ofFnEqMatrixGt] at hEcImpl
  choose unpairPair houseCoeff using fun l => hHbasisInrIdentity (arithmeticSchemeSetting N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← intermediateFieldEqTop_17 N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => evalEqDerivative x (htop ▸ IntermediateField.mem_top (x := f i))
  choose castInProof_2 hasCompactSupportInProof_5 using fun i => encIdentity extInProof_5 (rename Fin.val (A i))
  choose Bc hBc using fun i => encIdentity extInProof_5 (rename Fin.val (B i))
  choose e U hU using fun i b => subEqSubmoduleSystem_3 (fun j => x j / x b) _ (hspanImpl i b)
  choose Uc hUc using fun i b I => encIdentity extInProof_5 (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : SpacePtsConditionCondition, c = (Dc, List.ofFn idealInProof_3, List.ofFn subalgebraInProof_29, m, List.ofFn (fun i => (castInProof_2 i, Bc i)),
      List.ofFn unpairPair, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have hc2Impl : c.2.1 = List.ofFn idealInProof_3 := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn subalgebraInProof_29 := by rw [hc]
  have hc4Impl : c.2.2.2.1 = m := by rw [hc]
  have complexInProof_9 : c.2.2.2.2.1 = List.ofFn (fun i => (castInProof_2 i, Bc i)) := by rw [hc]
  have hc6Impl : c.2.2.2.2.2.1 = List.ofFn unpairPair := by rw [hc]
  have hc7 : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have hMonomialIdentity : (fun k => (matrixGt_3 N η T k : ℂ)) = comapEqValuation T η := funext (matrixGtIdentity_3 N η T hT)
  have hAevalIdentity_31 : c.1.val (comapEqValuation T η) = (aeval (matrixGt_3 N η T) D : ℂ) := by
    rw [hc1, hDrestrict, polynomialIdentity_6, hMonomialIdentity]
  have hRangeIdentity_44 : logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η) =
      fun k => ((logGtRec (aeval (matrixGt_3 N η T) D)⁻¹ (intermediateFieldSubsetAdjoin N η) k : intermediateFieldRatFunc N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [hAevalIdentity_31]
    | succ k => exact (congrFun (rangeIdentity_133 N η) k).symm
  have hcoord : ∀ j : Fin (M + 1), c.coordImpl N T η j = x j := by
    intro j
    rw [SpacePtsConditionCondition.coordImpl, hRangeIdentity_44, hc2Impl, ofFnIdentity_4 _ _ j.2, hPc, ← polynomialIdentity_6, hP]
  have hOfFn : ∀ j : Fin (M + 1),
      logGtRec (c.coordImpl N T η j) (comapEqValuation T η) = fun k => ((logGtRec (x j) (matrixGt_3 N η T) k : intermediateFieldRatFunc N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact hcoord j
    | succ k => exact (matrixGtIdentity_3 N η T hT k).symm
  have equationInProof : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.valuationIdentity_5 N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (logGtRec (x j) (matrixGt_3 N η T)) ((subalgebraInProof_29 j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (extInProof_5 (subalgebraInProof_29 j) []).2.2.2.2.2.1]
      exact (hEcImpl j).1
    have h1 : aeval (logGtRec (x j) (matrixGt_3 N η T)) (pderiv 0 ((subalgebraInProof_29 j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← searchProcedureTendstoBound extInProof_5]
      exact (hEcImpl j).2
    have hderImpl := aevalIdentity_162 (δ l) (matrixGt_3 N η T) T.length l l.2
      (fun k hk => by rw [matrixGt_3, valueEqZero_362 _ _ hk])
      (fun k hk => by rw [matrixGtIdentity_8 N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have hvalImpl : δ l (x j) = -aeval (logGtRec (x j) (matrixGt_3 N η T)) (pderiv ((l : ℕ) + 1) ((subalgebraInProof_29 j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (logGtRec (x j) (matrixGt_3 N η T)) (pderiv 0 ((subalgebraInProof_29 j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination hderImpl
    rw [SpacePtsConditionCondition.valuationIdentity_5, hc3, ofFnIdentity_4 _ _ j.2, hOfFn j, ← aevalAevalIdentity_9, ← aevalAevalIdentity_9, searchProcedureTendstoBound extInProof_5,
      searchProcedureTendstoBound extInProof_5, hvalImpl]
    push_cast
    ring
  have hMatrixGt : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.adjugateEqPerm N T η b (List.ofFn fun a => (I a : ℕ)) = ((matrixDependent ⇑δ fun a => x (I a) / x b : intermediateFieldRatFunc N η) : ℂ) := by
    intro b I
    rw [SpacePtsConditionCondition.adjugateEqPerm, matrixDependent]
    refine Eq.trans ?_ (RingHom.map_det (intermediateFieldRatFunc N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [ofFnIdentity_4 _ _ a.2, equationInProof l (I a), equationInProof l b, hcoord (I a), hcoord b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have hform : ∀ i : Fin (T.length + 1), c.natDegreeIdentity N T η i = f i := by
    intro i
    rw [SpacePtsConditionCondition.natDegreeIdentity, complexInProof_9, ofFnIdentity_4 _ _ i.2]
    dsimp only
    rw [hasCompactSupportInProof_5, hBc, aeval_rename, aeval_rename,
      show c.coordImpl N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext hcoord,
      ← polynomialIdentity_6, ← polynomialIdentity_6, hAB i]
    norm_cast
  unfold SpacePtsConditionCondition.IsAdmissibleImpl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAevalIdentity_31]
    exact_mod_cast hD
  · have := hcoord 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [hc2Impl, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [hc2Impl, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [hcoord ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold CharZeroValuationSubringCondition_2
      rw [hc3, ofFnIdentity_4 _ _ hj, hOfFn ⟨j, hj⟩, ← aevalAevalIdentity_9, ← aevalAevalIdentity_9]
      exact ⟨by exact_mod_cast (hEcImpl _).1, by exact_mod_cast (hEcImpl _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← arithmeticSearchHeightsEq_2 N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [hc2Impl, List.length_ofFn]; exact j.2, ?_⟩
      rw [hcoord j, ← arithmeticSearchHeightsEq_2 N η hi, h]
  · intro l hl
    unfold CharZeroValuationSubringCondition_2
    have key : logGtRec (comapEqValuation T η l) (comapEqValuation (List.range T.length) fun i => c.natDegreeIdentity N T η (i + 1) / c.natDegreeIdentity N T η 0) =
        fun k => ((logGtRec (arithmeticSchemeSetting N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          intermediateFieldRatFunc N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [aIdentity_13, aIdentity_13, ← matrixGtIdentity_8 N η T hl, matrixGtIdentity_3 N η T hT]
      | succ k =>
        rw [addIdentity_105, addIdentity_105]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.natDegreeIdentity N T η 0 = f 0 := hform 0
          rw [rangeIdentity_15 _ _ hk, ofFnIdentity_4 _ _ hk, hform ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [valueEqZero_362 _ _ (by simpa using hk), ofFnEqD _ _ (by simpa using hk)]
          rfl
    rw [hc6Impl, ofFnIdentity_4 _ _ hl, key, ← aevalAevalIdentity_9, ← aevalAevalIdentity_9]
    exact ⟨by exact_mod_cast (houseCoeff _).1, by exact_mod_cast (houseCoeff _).2⟩
  · intro i hi b hb
    rw [hc2Impl, List.length_ofFn] at hb
    dsimp only
    rw [hc7, ofFnIdentity_4 _ _ hi, ofFnIdentity_4 _ _ hb]
    dsimp only
    rw [hc4Impl, List.map_map, Finset.sum_map_toList, hform ⟨i, hi⟩]
    have hU' := congrArg (fun z : intermediateFieldRatFunc N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have infinitePlaceInProof_41 : (fun j => c.coordImpl N T η j / c.coordImpl N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : intermediateFieldRatFunc N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [hcoord j, hcoord ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, infinitePlaceInProof_41, ← polynomialIdentity_6, rangeEqProd_2]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ofFnIdentity_4 _ _ k.2, hMatrixGt ⟨b, hb⟩]

end Arithmetic.SearchHeights
