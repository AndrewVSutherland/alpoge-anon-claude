module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.IntegralPointCorollaries.NatDegree

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private lemma encardLeN {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (hn0Impl : n ≠ 0) :
    ({p : F × F | mvPolynomialIteratedPreimage n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
  classical
  set P : F[X] := C (φ.coeff n) * X ^ n - C m with hPdef
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff · 0) h
    simp only [hPdef, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm hn0Impl, ↓reduceIte,
      coeff_zero, zero_sub, neg_eq_zero] at h0
    exact hm h0
  have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
    (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [coeffIdentity_107] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, hPdef]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem liftCondition_189 : LiftCondition_238 := by
  intro argumentInProof_14 conjHpreimageSub G G' hG depInProof_137 n hn F _ _ φ m hφ hm
  have hn0Impl : n ≠ 0 := by omega
  have hdegImpl : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := argumentInProof_14 F n φ m (by omega) hm hφ.1 hpos
  have aevalElim_16 := depInProof_137 n F K _ t y hK (conjHpreimageSub F K n φ m t y hn hm hφ hK hM) hM (degreeLe_11 m hdegImpl)
    (isPrimitiveInProof φ hm hn0Impl)
  set S := {p : F × F | mvPolynomialIteratedPreimage n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have hNeInProof : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) aevalElim_16
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [evalIdentity_213 hdegImpl a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, hHmonoArithmetic, -⟩ := iterateSuccPos G hG.1
  have hG1Impl : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans hG1Impl)
  have hsum : G b + n ≤ G' b :=
    ((hHmonoArithmetic 1 b _ _ hG1Impl hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add hNeInProof (encardLeN φ hm hn0Impl)
    _ ≤ G' b := by exact_mod_cast hsum

end Corollaries.Integral
