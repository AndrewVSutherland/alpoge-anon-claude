import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

namespace PlaceImpl

theorem inlInProof_5 (n : ℤ) : P.oneLeFinrank n 0 := Or.inl rfl

theorem leTransInProof {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.oneLeFinrank m a) : P.oneLeFinrank n a :=
  ha.imp_right fun h' => le_trans h h'

theorem valuationIdentityIff {n : ℤ} {a : F} (ha : a ≠ 0) : P.oneLeFinrank n a ↔ n ≤ P.valuationIdentity a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem valuationIdentityIffExp (hM : PlaceValuationIdentityCondition_2) : P.valuationIdentity (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem orderIdentity (hM : PlaceValuationIdentityCondition_2) {a : F} (ha : a ≠ 0) : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.valuationIdentityIffExp hM] at h
  omega

theorem valuationIdentityIdentity_2 (hM : PlaceValuationIdentityCondition_2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.valuationIdentity (a / b) = P.valuationIdentity a - P.valuationIdentity b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.orderIdentity hM hb]
  ring

theorem orderIdentity_3 (hM : PlaceValuationIdentityCondition_2) {a : F} (ha : a ≠ 0) (n : ℕ) : P.valuationIdentity (a ^ n) = n * P.valuationIdentity a := by
  induction n with
  | zero => simp [P.valuationIdentityIffExp hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem valuationIdentityIdentity (hM : PlaceValuationIdentityCondition_2) {a : F} (ha : a ≠ 0) (n : ℤ) : P.valuationIdentity (a ^ n) = n * P.valuationIdentity a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.orderIdentity_3 hM ha]
  · rw [zpow_neg, zpow_natCast, P.orderIdentity hM (pow_ne_zero m ha), P.orderIdentity_3 hM ha]
    ring

theorem valuationIdentityEqZero_5 (hM : PlaceValuationIdentityCondition_2) : P.valuationIdentity (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.valuationIdentityIffExp hM] at h
  omega

theorem valuationIdentityIdentity_6 (hM : PlaceValuationIdentityCondition_2) (a : F) : P.valuationIdentity (-a) = P.valuationIdentity a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.valuationIdentityEqZero_5 hM, zero_add]

theorem unfoldMapNeg (hM : PlaceValuationIdentityCondition_2) {n : ℤ} {a : F} (ha : P.oneLeFinrank n a) : P.oneLeFinrank n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.valuationIdentityIdentity_6 hM])

theorem subEqAddNeg (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) {n : ℤ} {a b : F} (ha : P.oneLeFinrank n a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.unfoldMapNeg hM hb)

theorem algebraMapInProof_3 (hM : PlaceValuationIdentityCondition_2) {n m : ℤ} {a b : F} (ha : P.oneLeFinrank n a) (hb : P.oneLeFinrank m b) :
    P.oneLeFinrank (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases hb0Impl : b = 0
  · exact Or.inl (by simp [hb0Impl])
  exact Or.inr (by rw [hM k F P a b ha0 hb0Impl]; omega)

theorem valuationIdentityIdentity_7 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {c : k} (hc : c ≠ 0) (a : F) :
    P.valuationIdentity (algebraMap k F c * a) = P.valuationIdentity a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem algebraMapInProof_4 (hC : PlaceValuationIdentityCondition_3) (c : k) : P.oneLeFinrank 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem sumMembership (hA : PlaceCondition) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank n (f i)) : P.oneLeFinrank n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cEqZero_2 (hC : PlaceValuationIdentityCondition_3) {c : k} (h : P.oneLeFinrank 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem evalIdentity_6 (hP : PlaceValuationIdentityCondition_5) : P.valuationIdentity P.aevalIff_4 = 1 := by
  have h : ∃ z : F, P.valuationIdentity z = 1 := hP k F P
  unfold aevalIff_4
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem aevalIffNeZero (hP : PlaceValuationIdentityCondition_5) : P.aevalIff_4 ≠ 0 := by
  intro h
  have := P.evalIdentity_6 hP
  rw [h] at this
  unfold valuationIdentity at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold sSupIsLocalRing at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem algebraMapInProof_8 (hV : PlaceAlgebraMapCondition) {a : F} (ha : P.oneLeFinrank 0 a) :
    P.oneLeFinrank 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem aevalEqC (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) {a : F} {c : k}
    (h : P.oneLeFinrank 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.oneLeFinrank 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.leTransInProof (by norm_num) h) (P.algebraMapInProof_4 hC c)
  have h1 := P.algebraMapInProof_8 hV ha
  have h3 := P.subEqAddNeg hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.cEqZero_2 hC h3)

theorem algebraMapEqC (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.aevalEqC hM hA hC hV (Or.inl (sub_self _))

theorem addNePadicValRat (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) {a b : F}
    (ha : P.oneLeFinrank 0 a) (hb : P.oneLeFinrank 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.aevalEqC hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.algebraMapInProof_8 hV ha) (P.algebraMapInProof_8 hV hb)

theorem algebraMapInProof_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) {a b : F}
    (ha : P.oneLeFinrank 0 a) (hb : P.oneLeFinrank 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.aevalEqC hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_8 hV ha) hb
  · simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC (P.val a)) (P.algebraMapInProof_8 hV hb)

end PlaceImpl

theorem EqnLocallyOpensToBaseData.mLeAdd (D E : EqnLocallyOpensToBaseData k F) : (D + E).asIdealEqP = D.asIdealEqP + E.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem EqnLocallyOpensToBaseData.mapNegEq (D : EqnLocallyOpensToBaseData k F) : (-D).asIdealEqP = -D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem EqnLocallyOpensToBaseData.aevalLeTotalDegree (D E : EqnLocallyOpensToBaseData k F) : (D - E).asIdealEqP = D.asIdealEqP - E.asIdealEqP := by
  rw [sub_eq_add_neg, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mapNegEq, sub_eq_add_neg]

theorem EqnLocallyOpensToBaseData.minpolyLeNatDegree (n : ℤ) (D : EqnLocallyOpensToBaseData k F) : (n • D).asIdealEqP = n * D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem withZeroExpLeExpLe (hI : PlaceCondition_2) {D E : EqnLocallyOpensToBaseData k F} (h : D ≤ E) : pImpl k D ≤ pImpl k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.leTransInProof (by have := h P; omega) (hf P)

theorem algebraMapMembership_4 (hI : PlaceCondition_2) (hC : PlaceValuationIdentityCondition_3) (c : k) : algebraMap k F c ∈ pImpl k 0 := by
  rw [hI k F]
  intro P
  simpa using P.algebraMapInProof_4 hC c


theorem PlaceImpl.pEqQ {P Q : PlaceImpl k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', h1Impl, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem EqnLocallyOpensToBaseData.wittVectorIdentity_3 (φ : PlaceImpl k F → ℤ) (h : (Function.support φ).Finite) (P : PlaceImpl k F) :
    EqnLocallyOpensToBaseData.wittVector_11 φ P = φ P := by
  unfold EqnLocallyOpensToBaseData.wittVector_11
  rw [dif_pos h]
  rfl

theorem valuationIdentityIdentity_4 (hZImpl : PlaceValuationIdentityCondition_6) {f : F} (hf : f ≠ 0) (P : PlaceImpl k F) : evalLePow k f P = P.valuationIdentity f :=
  EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (hZImpl k F f hf) P

end Arithmetic.FunctionFieldCurves
