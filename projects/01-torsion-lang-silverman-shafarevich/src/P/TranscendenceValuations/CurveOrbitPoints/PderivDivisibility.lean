import P.TranscendenceValuations.CurveOrbitPoints.Split

namespace FunctionFieldHeights
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ]

def pderivDivisibility {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem pderivDivisibilityNeZero_3 {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : pderivDivisibility D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g g0Impl h => funext (Fin.cases g0Impl (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, g0Impl] using h i hi)))
      intro g h
      refine h0 g (by_contra fun g0Impl => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (algebraMapIff_16 hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [g0Impl]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, g0Impl] using hc 0
  intro h
  obtain ⟨g, g0Impl, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact g0Impl (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem pderivDivisibilityIdentity_4 {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    pderivDivisibility (g • D) (a • m) = a ^ r * g ^ r.choose 2 * pderivDivisibility D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [pderivDivisibility, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, pderivDivisibility]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem pderivDivisibility_9 {r : ℕ} (v : PlaceImpl k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.WithTopCondition (m j) (n j)) (hD : ∀ j u, v.WithTopCondition u (n j) → v.WithTopCondition (D u) (n j)) :
    v.WithTopCondition (pderivDivisibility D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.WithTopCondition (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [pderivDivisibility, Matrix.det_apply']
  refine PlaceImpl.WithTopCondition.mprInProof fun σ _ => ?_
  simpa using (v.algebraMapInProof_4 ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (PlaceImpl.WithTopCondition.inlMemInr (s := Finset.univ) fun j _ => h (σ j) j)

theorem addLeValuationIdentity (v : PlaceImpl k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : pderivDivisibility D m ≠ 0) : (∀ n, (∀ j, v.WithTopCondition (m j) n) → r * n + r.choose 2 * v.valuationIdentityIdentity_17 D ≤ v.valuationIdentity (pderivDivisibility D m)) ∧
      ∑ j, v.valuationIdentity (m j) + r.choose 2 * (v.valuationIdentityIdentity_17 D - 1) ≤ v.valuationIdentity (pderivDivisibility D m) := by
  have t0 := v.valuationIdentityNeZero_2
  have d0 := (v.valuationIdentityDistinct_4 hD (u := v.valuationIdentity_2) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.WithTopCondition (pderivDivisibility (g • D) (a • m)) n →
      n ≤ r * v.valuationIdentity a + r.choose 2 * v.valuationIdentity g + v.valuationIdentity (pderivDivisibility D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [pderivDivisibilityIdentity_4, v.valuationIff_3 (mul_ne_zero h1 hm), v.orderIdentity_2 h1 hm,
      v.orderIdentity_2 (pow_ne_zero r ha) (pow_ne_zero _ hg), v.orderIdentity_3, v.orderIdentity_3] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (pderivDivisibility_9 v _ _ (fun _ => 0)
      (fun j => by simpa using (v.valuationIdentity_16 (v.valuationIdentity_2 ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [PlaceImpl.valuationIdentityIdentity_17] using (v.valuationIdentity_16 (D v.valuationIdentity_2)⁻¹).mul (v.valuationIdentityExistsLe D hu))
    simp [PlaceImpl.valuationIdentityIdentity_17] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (pderivDivisibility_9 v _ _ (fun j => v.valuationIdentity (m j))
      (fun j => by simpa using v.valuationIdentity_16 (m j)) fun _ u hu =>
        ((v.valuationIdentity_16 (v.valuationIdentity_2 / D v.valuationIdentity_2)).mul (v.valuationIdentityMono D hu)).mono (by
          simp [v.valuationIdentityIdentity_2 t0 d0, PlaceImpl.valuationIdentityIdentity_17]))
    simp [v.valuationIdentityIdentity_2 t0 d0, PlaceImpl.valuationIdentityIdentity_17] at this ⊢
    linarith

theorem aevalIdentityLeMul_2 {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * aevalIdentity_3 k Φ ≤ r * ht k m := by
  have hW := pderivDivisibilityNeZero_3 valueNeZero_79 hm
  have h1 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => r * -v.logUniv_3 m :=
    (placeDistinct_4 m).subset fun v hvImpl => neg_ne_zero.1 (right_ne_zero_of_mul hvImpl)
  have h2 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => v.valuationIdentity (pderivDivisibility (aevalEqPolynomial k Φ) m) := placeDistinct_2 _
  rw [← add_zero (r * ht k m), ← placeEqZero (k := k) (pderivDivisibility (aevalEqPolynomial k Φ) m), aevalIdentity_3, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((placeDistinct_3 _).subset fun v hvImpl => right_ne_zero_of_mul hvImpl) (h1.add h2)
    fun v => ?_
  linarith [(addLeValuationIdentity v valueNeZero_79 hW).1 _ (v.placeNegNeg m)]

theorem cardBound_188 {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (PlaceImpl k Φ))
    (hS : ∀ v : PlaceImpl k Φ, v ∉ S → ∀ i j, v.valuationIdentity (m i) = v.valuationIdentity (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - aevalIdentity_3 k Φ) := by
  classical
  have hW := pderivDivisibilityNeZero_3 valueNeZero_79 hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have hupImpl : ∀ j : Fin r, pderivDivisibility (aevalEqPolynomial k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * pderivDivisibility (aevalEqPolynomial k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (aevalEqPolynomial k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : PlaceImpl k Φ, -v.logUniv_3 m + ∑ j, v.valuationIdentity (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.valuationIdentityIdentity_17 (aevalEqPolynomial k Φ)) +
        v.valuationIdentity (pderivDivisibility (aevalEqPolynomial k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.valuationIdentityDistinct_3 (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with hvImpl
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(addLeValuationIdentity v valueNeZero_79 hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (addLeValuationIdentity v valueNeZero_79 (hupImpl j ▸ mul_ne_zero c0 hW)).2
        rw [hupImpl, v.orderIdentity_2 c0 hW, v.algebraMapEqZero] at h1
        simp only [Function.apply_update fun _ => v.valuationIdentity] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (addLeValuationIdentity v valueNeZero_79 hW).1 _ fun j => v.placeNegNeg m j.succ
      simp only [fun j => (hS v hvImpl j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => -v.logUniv_3 m :=
    (placeDistinct_4 m).subset fun v hvImpl => neg_ne_zero.1 hvImpl
  have f2 : ∀ u, Function.HasFiniteSupport fun v : PlaceImpl k Φ => v.valuationIdentity u := placeDistinct_2
  have f3Impl : Function.HasFiniteSupport fun v : PlaceImpl k Φ => ∑ j, v.valuationIdentity (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v hvImpl =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl; Set.mem_iUnion.2 ⟨j, h⟩
  have f4 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v hvImpl => by simpa using hvImpl
  have f5 : Function.HasFiniteSupport fun v : PlaceImpl k Φ => v.valuationIdentityIdentity_17 (aevalEqPolynomial k Φ) := placeDistinct_3 _
  have pairIdentity_2 : Function.HasFiniteSupport fun v : PlaceImpl k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.valuationIdentityIdentity_17 (aevalEqPolynomial k Φ)) :=
    (f4.union f5).subset fun v hvImpl => Function.support_sub _ _ (right_ne_zero_of_mul hvImpl)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add f3Impl) (pairIdentity_2.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 f3Impl, finsum_add_distrib pairIdentity_2 (f2 _), ← mul_finsum, finsum_sub_distrib f4 f5,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v hvImpl => by simpa using hvImpl] at h
  simpa [placeEqZero, ht, aevalIdentity_3] using h

end FunctionFieldHeights
