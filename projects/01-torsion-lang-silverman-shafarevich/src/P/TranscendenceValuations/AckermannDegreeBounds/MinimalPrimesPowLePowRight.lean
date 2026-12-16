import P.TranscendenceValuations.AckermannDegreeBounds.CardTotalDegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.K
open MvPolynomial Module Set
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem HsImpl.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : HsImpl k z D a) (h' : HsImpl k z D' b) : HsImpl k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem HsImpl.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : HsImpl k z D a) (e : D ≤ D') : HsImpl k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem normLeRange {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem finitePlaceEqAlgebraMap [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : TotalDegreeTopCondition S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, AlgImpl k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ HsImpl k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, j1Impl, j2Impl⟩ := submoduleEqLinearMap (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, addBound⟩ := irreducibleIff (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact j1Impl)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans j2Impl
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff j1Impl).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((addBound R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (derivIdealSheafIterate_pow_le hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 addBound
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, q1Impl, q2Impl⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := q2Impl p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine normLeRange q1Impl fun i => ?_
  obtain ⟨l, hl⟩ := q2Impl i
  rw [hl, ← d2]
  exact aevalInProof_13 _ (d1 l) O o
theorem cardAddBound_2 : MvPolynomialTopCondition := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 addBound using fun o : Option ι => finitePlaceEqAlgebraMap hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (derivIdealSheafIterate_pow_le hT _))
  have h : ∀ o : Option ι, HsImpl AlgebraicClosureCarrier (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aevalInProof_13 _ le_rfl).mul (addBound o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem cardLeTrans : BinaryPolynomialTopCondition := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (topEqAlg (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨algInProof ξ, h.2⟩⟩⟩
theorem cardKey_3 : BinaryPolynomialTotalDegreeCondition := fun N => by
  obtain ⟨c, hc⟩ := nonsingularInProof (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : colIdentityMemValuationSubring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : colIdentityMemValuationSubring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
      simp only [aevalIff_15, aeval_rename]
      by_cases i : AlgebraicIndependentIntermediate (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (topIffIdeal.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q q1Impl q2Impl q3Impl using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => q1Impl Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => q2Impl Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => q3Impl Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (cardBound_70 hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := key .inl
  obtain ⟨q', hIdealSpanIdentity, hMulIdentity_31, hAddIdentity_87⟩ := key .inr
  refine ⟨q, q', q1Impl, hIdealSpanIdentity, q2Impl, hMulIdentity_31, fun a b h ha hb => ?_⟩
  haveI : (colLeSpan AlgebraicClosureCarrier (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := colLeSpan AlgebraicClosureCarrier (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => q3Impl _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => hAddIdentity_87 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := aevalIff_15.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aevalIff_15, aeval_rename]
  · have := aevalIff_15.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aevalIff_15, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(topIffIdeal.2 hQ).1, le⟩
theorem elimInl_23 : IsAlgClosedAlgCondition := fun N Ω Ω' _ _ _ _ _ ξ finiteIndexInProof η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := algebraMapIdentity_9 (z := Sum.elim finiteIndexInProof η') .inl i' (Sum.forall.2 ⟨algInProof finiteIndexInProof, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end ProjectiveDynamics.K
