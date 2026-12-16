import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Arithmetic.MilnorWood.Order

namespace Arithmetic.MilnorWood.TranspositionSystems

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma sublistInProof (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (cardEqPos ε v l).2.Sublist l
  | _, [] => by simp [cardEqPos]
  | v, i :: l => by
    unfold cardEqPos
    split_ifs
    · exact (sublistInProof ε _ l).cons_cons i
    · exact (sublistInProof ε v l).cons i

private lemma consAppendEq (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    cardEqPos ε v (u ++ w) = ((cardEqPos ε (cardEqPos ε v u).1 w).1, (cardEqPos ε v u).2 ++ (cardEqPos ε (cardEqPos ε v u).1 w).2)
  | _, [], _ => by simp [cardEqPos]
  | v, i :: u, w => by
    simp only [List.cons_append, cardEqPos]
    split_ifs <;> simp [consAppendEq ε _ u w]

private lemma sublistLengthLeMem (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (cardEqPos ε v (u ++ c :: w)).2 = u ++ c :: w) : (cardEqPos ε v u).1 ∈ ε c := by
  rw [consAppendEq] at h
  have h1 := (sublistInProof ε v u).length_le
  have h2 := (sublistInProof ε (cardEqPos ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (cardEqPos ε (cardEqPos ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (sublistInProof ε (cardEqPos ε v u).1 w).length_le
  simp only [cardEqPos, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma pairwiseGetLast (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u sumMemSubmodule_2 : List (Fin d)), (cardEqPos ε v L).2 = u ++ sumMemSubmodule_2 → ∀ j ∈ L, (cardEqPos ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, sumMemSubmodule_2.head? = some b ∧ b ≤ j
  | [], _, v, u, sumMemSubmodule_2, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, sumMemSubmodule_2, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (cardEqPos ε w L).2, i < a := fun w a ha => hL.1 a ((sublistInProof ε w L).subset ha)
    by_cases hvImpl : v ∈ ε i
    · simp only [cardEqPos, hvImpl, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (cardEqPos ε (matrixGeneralLinearGroup (ε i) v) u').1 ∈ ε j := by simpa [cardEqPos, hvImpl] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (cardEqPos ε (matrixGeneralLinearGroup (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine pairwiseGetLast ε L hL.2 _ u' sumMemSubmodule_2 hK j hj hx' ?_
          intro a haaImpl
          rcases u' with _ | ⟨b, u''⟩
          · simp at haaImpl
          · exact ha a (by rw [List.getLast?_cons_cons]; exact haaImpl)
    · simp only [cardEqPos, hvImpl, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact hvImpl (by simpa [cardEqPos] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (cardEqPos ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact pairwiseGetLast ε L hL.2 v u sumMemSubmodule_2 hK j hj hx ha

private lemma polynomialIdentityEqOne {a b : Fin d} (h : a < b) : polynomialIdentity_2 (some a) (some b) = 1 := by
  simp only [polynomialIdentity_2]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma polynomialIdentityIdentity_85 {a b : Fin d} (h : b < a) : polynomialIdentity_2 (some a) (some b) = -1 := by
  simp only [polynomialIdentity_2]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem hbasisInrFinRange : ArithmeticCondition_134 := by
  intro hNF hbasisInr hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, frameInProof_8, hMap_12⟩ := hbasisInr (d + 2)
  have hBaseChangeIdentity_2 : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (cardEqPos ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    hBaseChangeIdentity_2.sublist (sublistInProof ε v _)
  have hδ : endInProof_2 ε v (cardLeAdd S) = matrixNeNatAbs (cardEqPos ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : KillingFormToSubmoduleCondition (existsNumberFieldFinrank (endInProof_2 ε v h)) ∧ matrixNeNatAbs (existsNumberFieldFinrank (endInProof_2 ε v h)) = endInProof_2 ε v h := by
    unfold existsNumberFieldFinrank
    exact Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = endInProof_2 ε v h) (hNF _ _).exists
  have edgeInProof_6 := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ existsNumberFieldFinrank (endInProof_2 ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (endInProof_2 ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', hNeInProof⟩ := frameInProof_8 (cardEqPos ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (existsNumberFieldFinrank (endInProof_2 ε v h))
  rw [hδ, ← hr.2, hK, hr', hMap_12 u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) hNeInProof]
  have hGetLast_3 := pairwiseGetLast ε _ hBaseChangeIdentity_2 v u v' hK
  have hordImpl : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [polynomialIdentityEqOne (hordImpl a (by simp [hu]) b rfl)]
        simp [polynomialIdentity_2]
  · have hx : (cardEqPos ε v u).1 ∈ ε c := sublistLengthLeMem ε v u w'' c (by rw [← hr']; exact edgeInProof_6)
    have hAlgebraMapLeT : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => hNeInProof b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, hMulEqLeMulOfOneLeLeft_4⟩ := hGetLast_3 c hAlgebraMapLeT hx (by simp [hu])
      rw [hb, List.head?_cons, polynomialIdentityEqOne (lt_of_le_of_ne hMulEqLeMulOfOneLeLeft_4 (hbc b hb))]
      simp [polynomialIdentity_2]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : KillingFormToSubmoduleCondition (u ++ c :: w''))
        rw [KillingFormToSubmoduleCondition, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, hMulEqLeMulOfOneLeLeft_4⟩ := hGetLast_3 c hAlgebraMapLeT hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, polynomialIdentityEqOne (hordImpl a (by simp [hu]) b (by simp [hb])),
          polynomialIdentityEqOne (lt_of_le_of_ne hMulEqLeMulOfOneLeLeft_4 (hbc b hb)), polynomialIdentityEqOne hlt]
        norm_num
      · rcases hvImpl : v'.head? with _ | b
        · rw [List.head?_cons, polynomialIdentityIdentity_85 hlt]
          simp [polynomialIdentity_2]
        · have hab := hordImpl a (by simp [hu]) b (by simp [hvImpl])
          rw [List.head?_cons, polynomialIdentityEqOne hab, polynomialIdentityIdentity_85 (hlt.trans hab), polynomialIdentityIdentity_85 hlt]
          norm_num

end Arithmetic.MilnorWood.TranspositionSystems
