import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem genEqOrder (i : Fin d) : gen i * gen i = (1 : DualNumberInProof d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem genIdentity_10 (i : Fin d) : (gen i)⁻¹ = (gen i : DualNumberInProof d) :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private theorem genIdentity_3 (i : Fin d) (l : List (Fin d)) : matrixNeNatAbs (i :: l) = gen i * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private theorem mulIdentity_80 (l m : List (Fin d)) : matrixNeNatAbs (l ++ m) = matrixNeNatAbs l * matrixNeNatAbs m := by
  simp [matrixNeNatAbs]

private theorem reverseIdentity_2 (l : List (Fin d)) : matrixNeNatAbs l.reverse = (matrixNeNatAbs l)⁻¹ := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons i l ih =>
    rw [List.reverse_cons, mulIdentity_80, ih, genIdentity_3 i l, mul_inv_rev, genIdentity_10]
    simp [matrixNeNatAbs]

private theorem mulEqOne_131 (e : Sym2 V) : matrixGeneralLinearGroup e * matrixGeneralLinearGroup e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [matrixGeneralLinearGroup, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem vIdentity_17 {e : Sym2 V} {v : V} (h : v ∉ e) : matrixGeneralLinearGroup e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [matrixGeneralLinearGroup, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem iffIndLiftMk (e : Sym2 V) (v : V) : matrixGeneralLinearGroup e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [matrixGeneralLinearGroup, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def dualNumber_20 (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : DualNumberInProof d := if v ∈ ε i then gen i else 1

private def polynomialIdentity_2 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × DualNumberInProof d) : V × DualNumberInProof d :=
  (matrixGeneralLinearGroup (ε i) x.1, x.2 * dualNumber_20 ε i x.1)

private theorem involutivePolynomialIdentity (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (polynomialIdentity_2 ε i) := by
  rintro ⟨v, w⟩
  have h1 : matrixGeneralLinearGroup (ε i) (matrixGeneralLinearGroup (ε i) v) = v := by
    rw [← Perm.mul_apply, mulEqOne_131, Perm.one_apply]
  have h2 : dualNumber_20 ε i (matrixGeneralLinearGroup (ε i) v) = dualNumber_20 ε i v := by
    simp only [dualNumber_20, iffIndLiftMk]
  have h3 : dualNumber_20 ε i v * dualNumber_20 ε i v = 1 := by
    unfold dualNumber_20
    split_ifs <;> simp [genEqOrder]
  show (matrixGeneralLinearGroup (ε i) (matrixGeneralLinearGroup (ε i) v), w * dualNumber_20 ε i v * dualNumber_20 ε i (matrixGeneralLinearGroup (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def permDualNumber (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × DualNumberInProof d) :=
  Function.Involutive.toPerm (polynomialIdentity_2 ε i) (involutivePolynomialIdentity ε i)

private theorem mulEqOne_127 (ε : Fin d → Sym2 V) (i : Fin d) : permDualNumber ε i * permDualNumber ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact involutivePolynomialIdentity ε i x

private def dualNumberPerm_2 (ε : Fin d → Sym2 V) : DualNumberInProof d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (matrixGeneralLinearGroup (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, mulEqOne_131, op_one])

private def mulActionZMod_2 (ε : Fin d → Sym2 V) : DualNumberInProof d →* (Perm (V × DualNumberInProof d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (permDualNumber ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, mulEqOne_127, op_one])

private theorem genIdentity_30 (ε : Fin d → Sym2 V) (i : Fin d) : dualNumberPerm_2 ε (gen i) = op (matrixGeneralLinearGroup (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem genIdentity_36 (ε : Fin d → Sym2 V) (i : Fin d) : mulActionZMod_2 ε (gen i) = op (permDualNumber ε i) :=
  PresentedGroup.toGroup.of _

private theorem unopIdentity_2 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (dualNumberPerm_2 ε (matrixNeNatAbs l)).unop v = (cardEqPos ε v l).1 := by
  induction l generalizing v with
  | nil => simp [matrixNeNatAbs, cardEqPos]
  | cons i l ih =>
    rw [genIdentity_3, map_mul, unop_mul, Perm.mul_apply, genIdentity_30, unop_op, ih]
    by_cases hvImpl : v ∈ ε i
    · simp [cardEqPos, hvImpl]
    · simp [cardEqPos, hvImpl, vIdentity_17 hvImpl]

private theorem unopEqMul (ε : Fin d → Sym2 V) (v : V) (w : DualNumberInProof d) (l : List (Fin d)) :
    (mulActionZMod_2 ε (matrixNeNatAbs l)).unop (v, w) = ((cardEqPos ε v l).1, w * matrixNeNatAbs (cardEqPos ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [matrixNeNatAbs, cardEqPos]
  | cons i l ih =>
    rw [genIdentity_3, map_mul, unop_mul, Perm.mul_apply, genIdentity_36, unop_op]
    show (mulActionZMod_2 ε (matrixNeNatAbs l)).unop (matrixGeneralLinearGroup (ε i) v, w * dualNumber_20 ε i v) = _
    rw [ih]
    by_cases hvImpl : v ∈ ε i
    · simp [cardEqPos, hvImpl, dualNumber_20, genIdentity_3, mul_assoc]
    · simp [cardEqPos, hvImpl, dualNumber_20, vIdentity_17 hvImpl]

private theorem sublistInProof (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (cardEqPos ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    by_cases hvImpl : v ∈ ε i
    · simp only [cardEqPos, hvImpl, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [cardEqPos, hvImpl, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem nilConsEq_7 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    cardEqPos ε v (cardEqPos ε v l).2 = cardEqPos ε v l := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    by_cases hvImpl : v ∈ ε i
    · simp only [cardEqPos, hvImpl, ↓reduceIte, ih]
    · simp only [cardEqPos, hvImpl, ↓reduceIte, ih]

private theorem overIdentity (l : List (Fin d)) :
    ∃ l', KillingFormToSubmoduleCondition l' ∧ matrixNeNatAbs l' = matrixNeNatAbs l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [genIdentity_3, genIdentity_3, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [genIdentity_3, ← hw, genIdentity_3, ← mul_assoc, genEqOrder, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [genIdentity_3, hw, genIdentity_3]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem toFinsetMembership {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    matrixNeNatAbs l ∈ intermediateFieldGt S := by
  induction l with
  | nil => simp [matrixNeNatAbs, (intermediateFieldGt S).one_mem]
  | cons i l ih =>
    rw [genIdentity_3]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem gIdentity_37 {S : Finset (Fin d)} {g : DualNumberInProof d} (hg : g ∈ intermediateFieldGt S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ matrixNeNatAbs l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [matrixNeNatAbs]⟩
  | one => exact ⟨[], by simp, by simp [matrixNeNatAbs]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), mulIdentity_80 l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), reverseIdentity_2 l⟩

private theorem gIdentity_7 (hn : MvPolynomialHouseExpHouseData) (g : DualNumberInProof d) : KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g :=
  Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g) (hn d g).exists

private theorem kIdentity_2 (hn : MvPolynomialHouseExpHouseData) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) : existsNumberFieldFinrank (matrixNeNatAbs l) = l :=
  (hn d (matrixNeNatAbs l)).unique (gIdentity_7 hn (matrixNeNatAbs l)) ⟨hl, rfl⟩

private theorem unopIdentity (hn : MvPolynomialHouseExpHouseData) (ε : Fin d → Sym2 V) (v : V) (g : DualNumberInProof d) :
    subalgebraMatrixInl ε v g = (dualNumberPerm_2 ε g).unop v := by
  have h := unopIdentity_2 ε v (existsNumberFieldFinrank g)
  rw [(gIdentity_7 hn g).2] at h
  exact h.symm

private theorem unopEqMul_2 (hn : MvPolynomialHouseExpHouseData) (ε : Fin d → Sym2 V) (v : V) (w g : DualNumberInProof d) :
    (mulActionZMod_2 ε g).unop (v, w) = (subalgebraMatrixInl ε v g, w * endInProof_2 ε v g) := by
  have h := unopEqMul ε v w (existsNumberFieldFinrank g)
  rw [(gIdentity_7 hn g).2] at h
  exact h

theorem unfoldForAllData : ArithmeticCondition_554 := by
  intro hn
  unfold ForAllDataGenCondition ForAllDataInProof
  intro d V _ _ ε v
  have injectiveWord : ∀ l, subalgebraMatrixInl ε v (matrixNeNatAbs l) = (cardEqPos ε v l).1 ∧ endInProof_2 ε v (matrixNeNatAbs l) = matrixNeNatAbs (cardEqPos ε v l).2 := by
    intro l
    have h := (unopEqMul_2 hn ε v 1 (matrixNeNatAbs l)).symm.trans (unopEqMul ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have honeImpl := unopEqMul_2 hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at honeImpl
  have hdd : ∀ g, endInProof_2 ε v (endInProof_2 ε v g) = endInProof_2 ε v g := by
    intro g
    show endInProof_2 ε v (matrixNeNatAbs (cardEqPos ε v (existsNumberFieldFinrank g)).2) = matrixNeNatAbs (cardEqPos ε v (existsNumberFieldFinrank g)).2
    rw [(injectiveWord _).2, nilConsEq_7]
  refine ⟨injectiveWord, honeImpl.1.symm, honeImpl.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, hdd g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : matrixNeNatAbs [i] = gen i := by simp [matrixNeNatAbs]
    obtain ⟨h1, h2⟩ := injectiveWord [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases hvImpl : v ∈ ε i
    · simp [cardEqPos, hvImpl, matrixNeNatAbs]
    · simp [cardEqPos, hvImpl, matrixNeNatAbs, vIdentity_17 hvImpl]
  · have h3 := unopEqMul_2 hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, unopEqMul_2 hn, unopEqMul_2 hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show subalgebraMatrixInl ε v (matrixNeNatAbs (cardEqPos ε v (existsNumberFieldFinrank g)).2) = (cardEqPos ε v (existsNumberFieldFinrank g)).1
    rw [(injectiveWord _).1, nilConsEq_7]
  · have hsub := sublistInProof ε v (existsNumberFieldFinrank (endInProof_2 ε v g))
    have hw : matrixNeNatAbs (cardEqPos ε v (existsNumberFieldFinrank (endInProof_2 ε v g))).2 = endInProof_2 ε v g := hdd g
    obtain ⟨l', hl', padicAlgClAlgebraMap_3, hlen, -⟩ := overIdentity (cardEqPos ε v (existsNumberFieldFinrank (endInProof_2 ε v g))).2
    have hnfImpl : existsNumberFieldFinrank (endInProof_2 ε v g) = l' := by rw [← hw, ← padicAlgClAlgebraMap_3, kIdentity_2 hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length hnfImpl).trans_le hlen)
  · rw [unopIdentity hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, hLogBound_44, rfl⟩ := gIdentity_37 hg
    obtain ⟨l', hl', padicAlgClAlgebraMap_3, -, hmem⟩ := overIdentity l
    have hnfImpl : existsNumberFieldFinrank (matrixNeNatAbs l) = l' := by rw [← padicAlgClAlgebraMap_3, kIdentity_2 hn hl']
    have hS : ∀ i ∈ existsNumberFieldFinrank (matrixNeNatAbs l), i ∈ S := by
      rw [hnfImpl]
      exact fun i hi => hLogBound_44 i (hmem i hi)
    exact ⟨toFinsetMembership (l := (cardEqPos ε v (existsNumberFieldFinrank (matrixNeNatAbs l))).2) fun i hi => hS i ((sublistInProof ε v _).subset hi), hS⟩

end Arithmetic.MilnorWood.TranspositionSystems
