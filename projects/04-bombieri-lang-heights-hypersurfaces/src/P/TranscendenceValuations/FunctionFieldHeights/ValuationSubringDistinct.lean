import P.TranscendenceValuations.UltraproductPlaces.Isomorphic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]

variable [CharZero κ] [Algebra.EssFiniteType κ Φ] {l l' : List (Finset Φ)} {a b : Finset Φ} {t : ℕ}

theorem polynomialNeZero_30 {R α : Type} [CommRing R] (s : Finset α) (p : α → Polynomial R)
    (h : ∃ j ∈ s, p j ≠ 0) : ∃ (e : ℕ) (q : α → Polynomial R), (∀ i ∈ s, p i = Polynomial.X ^ e * q i) ∧
      ∃ j ∈ s, (q j).coeff 0 ≠ 0 := by
  obtain ⟨j, hj, hpj, hminImpl⟩ : ∃ j ∈ s, p j ≠ 0 ∧ ∀ i ∈ s, p i ≠ 0 →
      (p j).natTrailingDegree ≤ (p i).natTrailingDegree := by
    obtain ⟨j, hj, hminImpl⟩ := Finset.exists_min_image (s.filter fun i => p i ≠ 0)
      (fun i => (p i).natTrailingDegree)
      (by obtain ⟨j, hj, h⟩ := h; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩)
    rw [Finset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, fun i hi hpi => hminImpl i (Finset.mem_filter.2 ⟨hi, hpi⟩)⟩
  have hdvd : ∀ i ∈ s, Polynomial.X ^ (p j).natTrailingDegree ∣ p i := by
    intro i hi
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    by_cases hpi : p i = 0
    · simp [hpi]
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd (hminImpl i hi hpi))
  have hq : ∀ i, ∃ q : Polynomial R, i ∈ s → p i = Polynomial.X ^ (p j).natTrailingDegree * q := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨q, hq⟩ := hdvd i hi
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨(p j).natTrailingDegree, q, fun i hi => hq i hi, j, hj, ?_⟩
  have h2 : (p j).coeff (p j).natTrailingDegree ≠ 0 :=
    (Polynomial.trailingCoeff_nonzero_iff_nonzero).2 hpj
  have h3 := Polynomial.coeff_X_pow_mul (q j) (p j).natTrailingDegree 0
  rw [zero_add, ← hq j hj] at h3
  rwa [h3] at h2

theorem isLocalRingEqAeval_2 (v : PlaceImpl κ Φ) {ι : Type} (x : ι → valuationSubringInProof_12 v) (t : valuationSubringInProof_12 v)
    (ht : IsLocalRing.residue (valuationSubringInProof_12 v) t = 0) (q : Polynomial (MvPolynomial ι κ)) :
    IsLocalRing.residue (valuationSubringInProof_12 v)
        (Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (valuationSubringInProof_12 v) (algebraMapMembership v)) x) t q) =
      aeval (fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) (q.coeff 0) := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add q]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_mul, ht,
    mul_zero, zero_add, ← RingHom.comp_apply, comp_eval₂Hom]
  rfl

theorem aevalEqPolynomial_31 (v : PlaceImpl κ Φ) {ι : Type} (x : ι → valuationSubringInProof_12 v) (t : valuationSubringInProof_12 v)
    (P : MvPolynomial (Option ι) κ) :
    aeval (fun o => Option.elim o (t : Φ) fun i => (x i : Φ)) P =
      ((Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (valuationSubringInProof_12 v) (algebraMapMembership v)) x) t
        (optionEquivLeft κ ι P) : valuationSubringInProof_12 v) : Φ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => cases n <;> simp [map_mul, hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem valueEqZero_883 (v : PlaceImpl κ Φ) {ι α : Type} (x : ι → valuationSubringInProof_12 v) (t : valuationSubringInProof_12 v)
    (ht : IsLocalRing.residue (valuationSubringInProof_12 v) t = 0) (ht0Impl : t ≠ 0)
    (hb : AlgebraicIndependent κ fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) (y : α → valuationSubringInProof_12 v)
    (hy : LinearIndependent (IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)))
      fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (y i))
    (s : Finset α) (p : α → Polynomial (MvPolynomial ι κ))
    (h : ∑ i ∈ s, Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (valuationSubringInProof_12 v) (algebraMapMembership v)) x) t (p i) *
      y i = 0) :
    ∀ i ∈ s, p i = 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨e, q, hpq, j, hj, hqjImpl⟩ := polynomialNeZero_30 s p hNeInProof
  have h1 : t ^ e * ∑ i ∈ s, Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (valuationSubringInProof_12 v) (algebraMapMembership v)) x)
      t (q i) * y i = 0 := by
    rw [Finset.mul_sum, ← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hpq i hi, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]; ring
  have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ ht0Impl)
  have h3 := congrArg (IsLocalRing.residue (valuationSubringInProof_12 v)) h2
  rw [map_sum, map_zero] at h3
  simp only [map_mul, isLocalRingEqAeval_2 v x t ht] at h3
  have hmem : ∀ r : MvPolynomial ι κ, aeval (fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) r ∈
      IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) := fun r =>
    IntermediateField.algebra_adjoin_le_adjoin κ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have h4 := linearIndependent_iff'.1 hy s (fun i => ⟨_, hmem ((q i).coeff 0)⟩)
    (by simpa [Algebra.smul_def] using h3) j hj
  have h5 : aeval (fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) ((q j).coeff 0) = 0 := by
    simpa using congrArg Subtype.val h4
  exact hqjImpl (hb (h5.trans (map_zero _).symm))

theorem dNeAdjoin_3 {K E α : Type} [Field K] [Field E] [Algebra K E] (S : Set E) (u : Finset α)
    (g : α → IntermediateField.adjoin K S) :
    ∃ d ∈ Algebra.adjoin K S, d ≠ 0 ∧ ∀ i ∈ u, d * (g i : E) ∈ Algebra.adjoin K S := by
  induction u using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert i u hi ih =>
    obtain ⟨d, hd, hd0Impl, hdu⟩ := ih
    obtain ⟨r, hr, c, hc, hrc⟩ := IntermediateField.mem_adjoin_iff_div.1 (g i).2
    by_cases hc0 : c = 0
    · refine ⟨d, hd, hd0Impl, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hrc, hc0, div_zero, mul_zero]; exact Subalgebra.zero_mem _
      · exact hdu k hk
    · refine ⟨d * c, Subalgebra.mul_mem _ hd hc, mul_ne_zero hd0Impl hc0, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hrc, mul_assoc, mul_div_cancel₀ _ hc0]; exact Subalgebra.mul_mem _ hd hr
      · rw [mul_comm d c, mul_assoc]; exact Subalgebra.mul_mem _ hc (hdu k hk)

theorem valuationIdentityIdentity_110 (v : PlaceImpl κ Φ) :
    ∃ t : valuationSubringInProof_12 v, (t : Φ) = v.valuationIdentity_2 ∧ IsLocalRing.residue (valuationSubringInProof_12 v) t = 0 := by
  have hlt : v.val v.valuationIdentity_2 < 1 := by
    rw [v.valuationIdentityEqExp, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hmem : v.valuationIdentity_2 ∈ valuationSubringInProof_12 v := by
    rw [Valuation.mem_valuationSubring_iff]; exact hlt.le
  refine ⟨⟨v.valuationIdentity_2, hmem⟩, rfl, ?_⟩
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 : v.val v.valuationIdentity_2 * v.val (w : Φ) = 1 := by
    have := congrArg (fun a : valuationSubringInProof_12 v => v.val (a : Φ)) hw
    simpa [map_mul] using this
  have h2 : v.val (w : Φ) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
  have h3 : v.val v.valuationIdentity_2 * v.val (w : Φ) ≤ v.val v.valuationIdentity_2 := mul_le_of_le_one_right' h2
  rw [h1] at h3
  exact absurd (lt_of_le_of_lt h3 hlt) (lt_irrefl 1)

theorem finiteDimensionalInProof_33 {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.EssFiniteType K E]
    (F : IntermediateField K E) [Algebra.IsAlgebraic F E] : FiniteDimensional F E := by
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp K F E
  obtain ⟨T, hT⟩ := (IntermediateField.fg_top_iff (F := F) (E := E)).mpr this
  have : FiniteDimensional F (IntermediateField.adjoin F (T : Set E)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [hT] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem essFiniteTypeInProof_7 {K E : Type} [Field K] [Field E] [Algebra K E] (S : Finset E)
    [FiniteDimensional (IntermediateField.adjoin K (Set.range ((↑) : S → E))) E] : Algebra.EssFiniteType K E := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := IntermediateField.adjoin K (Set.range ((↑) : S → E))) (M := E)
  apply IntermediateField.fg_top_iff.mp
  refine ⟨S ∪ Finset.univ.image f, ?_⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span (IntermediateField.adjoin K (Set.range ((↑) : S → E))) (Set.range f) :=
    hf ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact IntermediateField.subset_adjoin _ _ (by simp)
  | zero => exact zero_mem _
  | add y w _ _ hy hw => exact add_mem hy hw
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    refine mul_mem ?_ hy
    refine IntermediateField.adjoin.mono K _ _ ?_ c.2
    rintro _ ⟨i, rfl⟩
    simp

theorem essFiniteTypeInProof_8 (v : PlaceImpl κ Φ) (h : Algebra.trdeg κ (MeasureSubgroupEquivCondition v) + 1 = Algebra.trdeg κ Φ) :
    Algebra.EssFiniteType κ (MeasureSubgroupEquivCondition v) := by
  have hfin : Algebra.trdeg κ (MeasureSubgroupEquivCondition v) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (h ▸ trdeg_lt_aleph0 κ Φ)
  have : FinTrdeg κ (MeasureSubgroupEquivCondition v) := FinTrdeg.of_trdeg hfin
  obtain ⟨S, hS⟩ := exists_finset_isTranscendenceBasis κ (MeasureSubgroupEquivCondition v)
  let x : S → valuationSubringInProof_12 v := fun i => Function.surjInv IsLocalRing.residue_surjective (i : MeasureSubgroupEquivCondition v)
  have hxb : (fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)) = ((↑) : S → MeasureSubgroupEquivCondition v) :=
    funext fun i => Function.surjInv_eq _ _
  obtain ⟨t, ht1Impl, ht⟩ := valuationIdentityIdentity_110 v
  have ht0Impl : t ≠ 0 := fun h0 => v.valuationIdentityNeZero_2 (by rw [← ht1Impl, h0]; rfl)
  have hb : AlgebraicIndependent κ fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i) := hxb ▸ hS.1
  have hzi : AlgebraicIndependent κ (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro P hP
    rw [aevalEqPolynomial_31 v x t] at hP
    have h0 := valueEqZero_883 v x t ht ht0Impl hb (fun _ : Unit => (1 : valuationSubringInProof_12 v))
      (linearIndependent_unique_iff.2 (by simp)) {()} (fun _ => optionEquivLeft κ S P)
      (by simp only [Finset.sum_singleton, mul_one]; exact Subtype.ext hP) () (by simp)
    exact (optionEquivLeft κ S).injective (h0.trans (map_zero _).symm)
  have hT : IsTranscendenceBasis κ (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) := by
    refine hzi.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [← h, Cardinal.mk_option]
    have := hS.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id] at this
    rw [this]
  have := hT.isAlgebraic_field
  have : FiniteDimensional (IntermediateField.adjoin κ
      (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) Φ :=
    finiteDimensionalInProof_33 _
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range ((↑) : S → MeasureSubgroupEquivCondition v))) (MeasureSubgroupEquivCondition v) := by
    refine Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt (_root_.rank_le (n := Module.finrank
      (IntermediateField.adjoin κ (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) Φ)
      ?_) Cardinal.natCast_lt_aleph0)
    intro T hSubmoduleLeH
    let y : T → valuationSubringInProof_12 v := fun i => Function.surjInv IsLocalRing.residue_surjective (i : MeasureSubgroupEquivCondition v)
    have hy : LinearIndependent (IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (x i)))
        fun i => IsLocalRing.residue (valuationSubringInProof_12 v) (y i) := by
      rw [hxb]
      convert hSubmoduleLeH using 1
      funext i
      exact Function.surjInv_eq _ _
    have hli : LinearIndependent (IntermediateField.adjoin κ
        (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) fun i => (y i : Φ) := by
      rw [linearIndependent_iff']
      intro u g hg i hi
      obtain ⟨d, hd, hd0Impl, hdu⟩ := dNeAdjoin_3 _ u g
      have hP : ∀ k, ∃ P : MvPolynomial (Option S) κ, k ∈ u →
          aeval (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) P = d * (g k : Φ) := by
        intro k
        by_cases hk : k ∈ u
        · have := hdu k hk
          rw [Algebra.adjoin_range_eq_range_aeval] at this
          obtain ⟨P, hP⟩ := this
          exact ⟨P, fun _ => hP⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose P hP using hP
      have h0 := valueEqZero_883 v x t ht ht0Impl hb y hy u (fun k => optionEquivLeft κ S (P k)) (by
        apply Subtype.ext
        rw [show ((0 : valuationSubringInProof_12 v) : Φ) = 0 from rfl, ← mul_zero d, ← hg, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← aevalEqPolynomial_31, hP k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]
        ring) i hi
      have h1 : P i = 0 := (optionEquivLeft κ S).injective (h0.trans (map_zero _).symm)
      have h2 := hP i hi
      rw [h1, map_zero] at h2
      exact Subtype.ext ((mul_eq_zero.1 h2.symm).resolve_left hd0Impl)
    simpa using hli.fintype_card_le_finrank
  exact essFiniteTypeInProof_7 S
theorem getIdentity_6 {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (e i) = l₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => rfl⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simpa using he k
  | swap x y l₀ =>
    refine ⟨(Equiv.swap (0 : Fin (l₀.length + 2)) 1 : _), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · refine Fin.cases ?_ (fun m => ?_) k
      · simp
      · have h1 : (Equiv.swap (0 : Fin (l₀.length + 2)) 1) m.succ.succ = m.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            intro hm; have := congrArg Fin.val hm; simp at this)
        simp [h1]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e1.trans e2, fun i => by rw [Equiv.trans_apply, h2, h1]⟩

theorem lamInProof_61 {σ σ' ι ι' L : Type} [Field L] [Fintype σ] [Fintype σ'] [Fintype ι]
    [Fintype ι'] (j : Φ →+* L) (π : σ → ι) (π' : σ' → ι') (x : σ → Φ) (x' : σ' → Φ) (lam : σ → L)
    (E : σ ≃ σ') (e : ι ≃ ι') (hπ : ∀ s, π' (E s) = e (π s)) (hx : ∀ s, x' (E s) = x s)
    (h : SubMatrixRelEqCases j π x lam) : SubMatrixRelEqCases j π' x' (lam ∘ E.symm) := by
  obtain ⟨hrel, hgen, htrImpl⟩ := h
  refine ⟨fun i' => ?_, ?_, ?_⟩
  · rw [← hrel (e.symm i')]
    symm
    apply Finset.sum_equiv E
    · intro s
      simp [hπ, Equiv.eq_symm_apply]
    · intro s _
      simp [hx]
  · rw [EquivLike.range_comp]
    exact hgen
  · rw [← Fintype.card_congr e, ← Fintype.card_congr E]
    exact htrImpl

theorem toRingHomEqN (h : l.Perm l') (N : ℕ)
    (hN : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
      (lam : (Σ i : Fin l.length, l.get i) → L), SubMatrixRelEqCases j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
        Module.finrank (adjoin κ (Set.range lam)) L = N) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
      (lam : (Σ i : Fin l'.length, l'.get i) → L), SubMatrixRelEqCases j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
        Module.finrank (adjoin κ (Set.range lam)) L = N := by
  obtain ⟨e, he⟩ := getIdentity_6 h
  obtain ⟨L, fractionRingMvPolynomial_13, iA, j, lam, hs, hr⟩ := hN
  let E : (Σ i : Fin l.length, l.get i) ≃ (Σ i : Fin l'.length, l'.get i) :=
    { toFun := fun s => ⟨e s.1, ⟨s.2.1, by rw [he]; exact s.2.2⟩⟩
      invFun := fun s => ⟨e.symm s.1, ⟨s.2.1, by rw [← he, e.apply_symm_apply]; exact s.2.2⟩⟩
      left_inv := fun s => Sigma.subtype_ext (by simp) rfl
      right_inv := fun s => Sigma.subtype_ext (by simp) rfl }
  refine ⟨L, fractionRingMvPolynomial_13, iA, j, lam ∘ E.symm,
    lamInProof_61 _ _ _ _ _ _ E e (fun s => rfl) (fun s => rfl) hs, ?_⟩
  rw [EquivLike.range_comp]
  exact hr

theorem unfoldLengthEqEq (h : l.Perm l') : trdegSSup κ l = trdegSSup κ l' := by
  unfold trdegSSup
  have hlen := h.length_eq
  have hmem : (∀ c ∈ l, PlaceWithZeroCondition c) ↔ (∀ c ∈ l', PlaceWithZeroCondition c) := by simp only [h.mem_iff]
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, PlaceWithZeroCondition c
  · have hc' : Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', PlaceWithZeroCondition c :=
      ⟨by rw [← hlen]; exact hc.1, hmem.1 hc.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
    congr 1
    ext N
    exact ⟨fun hN => toRingHomEqN h N hN, fun hN => toRingHomEqN h.symm N hN⟩
  · have hc' : ¬ (Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', PlaceWithZeroCondition c) :=
      fun h' => hc ⟨by rw [hlen]; exact h'.1, hmem.2 h'.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
omit [CharZero κ] [Algebra.EssFiniteType κ Φ] in
theorem valueEqZero_1050 (h : Algebra.trdeg κ Φ ≠ l.length) : trdegSSup κ l = 0 := by
  unfold trdegSSup
  split_ifs with h1
  · exact absurd h1.1 h
  · rfl
theorem finrankIdentity_141 (L : Type) [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → L)
    (h : SubMatrixRelEqCases j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam) :
    Module.finrank (adjoin κ (Set.range lam)) L = Module.finrank κ Φ := by
  have hr : Set.range lam = ∅ := by
    rw [Set.range_eq_empty_iff]
    exact ⟨fun s => Fin.elim0 s.1⟩
  have hgen := h.gen
  rw [hr, Set.union_empty] at hgen
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ Subfield.closure (Set.range j.toRingHom) := by rw [hgen]; exact Subfield.mem_top y
    have hc : Subfield.closure (Set.range j.toRingHom) = j.toRingHom.fieldRange := by
      rw [← RingHom.coe_fieldRange]; exact Subfield.closure_eq _
    rw [hc] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hx⟩
  have hbot : adjoin κ (Set.range lam) = ⊥ := by
    rw [hr]; exact IntermediateField.adjoin_empty κ L
  have key : ∀ E : IntermediateField κ L, E = ⊥ → Module.finrank E L = Module.finrank κ L := by
    rintro E rfl; exact IntermediateField.finrank_bot'
  rw [key _ hbot]
  exact (AlgEquiv.ofBijective j ⟨j.injective, hsurj⟩).toLinearEquiv.finrank_eq.symm
theorem finrankIdentity_110 : trdegSSup κ ([] : List (Finset Φ)) = Module.finrank κ Φ := by
  unfold trdegSSup
  by_cases ht : Algebra.trdeg κ Φ = (([] : List (Finset Φ)).length : Cardinal)
  · have hc : Algebra.trdeg κ Φ = (([] : List (Finset Φ)).length : Cardinal) ∧
        ∀ c ∈ ([] : List (Finset Φ)), PlaceWithZeroCondition c := ⟨ht, fun c hc => by simp at hc⟩
    rw [if_pos hc]
    have hsetImpl : {N | ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
        (lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → L),
        SubMatrixRelEqCases j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
          Module.finrank (adjoin κ (Set.range lam)) L = N} = {Module.finrank κ Φ} := by
      ext N
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨L, _, _, j, lam, hs, rfl⟩
        exact finrankIdentity_141 L j lam hs
      · rintro rfl
        let lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → Φ :=
          fun s => Fin.elim0 s.1
        have hs : SubMatrixRelEqCases (AlgHom.id κ Φ).toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam := by
          refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
          · refine eq_top_iff.2 fun y _ => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
          · have h1 : Fintype.card (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) = 0 :=
              Fintype.card_eq_zero_iff.2 ⟨fun s => Fin.elim0 s.1⟩
            have h2 : Fintype.card (Fin ([] : List (Finset Φ)).length) = 0 := by simp
            rw [h1, h2, Nat.cast_zero, add_zero]
            have : Algebra.IsAlgebraic (AlgHom.id κ Φ).toRingHom.fieldRange Φ := by
              refine ⟨fun x => ?_⟩
              have hx : x ∈ (AlgHom.id κ Φ).toRingHom.fieldRange := ⟨x, rfl⟩
              have : algebraMap ((AlgHom.id κ Φ).toRingHom.fieldRange) Φ ⟨x, hx⟩ = x := rfl
              rw [← this]
              exact isAlgebraic_algebraMap _
            exact _root_.trdeg_eq_zero
        exact ⟨Φ, inferInstance, inferInstance, AlgHom.id κ Φ, lam, hs, finrankIdentity_141 Φ _ lam hs⟩
    rw [hsetImpl, csSup_singleton]
  · rw [if_neg (fun h => ht h.1)]
    symm
    apply Module.finrank_of_not_finite
    intro hfin
    apply ht
    have : Algebra.IsAlgebraic κ Φ := Algebra.IsIntegral.isAlgebraic
    rw [_root_.trdeg_eq_zero]
    simp
theorem trdegLeCard_3 {L σ : Type} [Field L] [Algebra κ L] [Fintype σ] (lam : σ → L) (s0 : σ)
    (h0 : lam s0 = 0) (hpos : 0 < Module.finrank (IntermediateField.adjoin κ (Set.range lam)) L) :
    Algebra.trdeg κ L ≤ ((Fintype.card σ - 1 : ℕ) : Cardinal) := by
  have : Module.Finite (IntermediateField.adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos hpos
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range lam)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
  have he : Algebra.adjoin κ (Set.range lam) = Algebra.adjoin κ (Set.range lam \ {0}) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Subalgebra.zero_mem _
      · exact Algebra.subset_adjoin ⟨hx, hx0⟩
    · exact Algebra.adjoin_mono Set.sdiff_subset
  rw [he] at h1
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range lam \ {0})).trans ?_
  have hsub : Set.range lam \ {0} ⊆ ((Finset.univ.erase s0).image lam : Finset L) := by
    rintro x ⟨⟨s, rfl⟩, hx⟩
    have hs : s ≠ s0 := by
      rintro rfl
      exact hx h0
    simp only [Finset.coe_image, Finset.coe_erase, Finset.coe_univ]
    exact ⟨s, ⟨Set.mem_univ _, hs⟩, rfl⟩
  refine (Cardinal.mk_le_mk_of_subset hsub).trans ?_
  rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
  exact_mod_cast (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)

theorem trdegBound_24 {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L) :
    Algebra.trdeg κ Φ + Algebra.trdeg j.toRingHom.fieldRange L ≤ Algebra.trdeg κ L := by
  have e := AlgEquiv.ofInjectiveField j
  have h1 := _root_.trdeg_add_le (R := κ) (S := j.fieldRange) (A := L)
  have h2 : Algebra.trdeg κ Φ = Algebra.trdeg κ j.fieldRange := by
    rw [← AlgHom.fieldRange_toSubalgebra] at e
    exact e.trdeg_eq
  rw [h2]
  exact h1

theorem valueEqZero_1166 (g : Φ) : trdegSSup κ ({g} :: l) = 0 := by
  unfold trdegSSup
  split_ifs with hc
  · apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro N ⟨L, _, _, j, lam, hs, rfl⟩
    by_contra hNeInProof
    push Not at hNeInProof
    let s0 : (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) :=
      ⟨⟨0, Nat.succ_pos _⟩, ⟨g, Finset.mem_singleton_self g⟩⟩
    obtain ⟨x, hx, hx0⟩ := hc.2 {g} List.mem_cons_self
    have hg : g ≠ 0 := by
      rw [Finset.mem_singleton] at hx
      rw [← hx]
      exact hx0
    have h0 : lam s0 = 0 := by
      have hr := hs.rel ⟨0, Nat.succ_pos _⟩
      have memSupportIffCoeffSum : ∀ (p : (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) → Prop) {_ : DecidablePred p} (s),
          s ∈ Finset.univ.filter p ↔ p s := by
        intro p _ s
        simp
      have hr' : lam s0 * j g = 0 := by
        rw [← hr]
        symm
        refine Finset.sum_eq_single_of_mem s0 ?_ ?_
        · exact (memSupportIffCoeffSum _ _).2 rfl
        rintro ⟨i, y⟩ hb hNeInProof
        exfalso
        apply hNeInProof
        have hi : i = ⟨0, Nat.succ_pos _⟩ := (memSupportIffCoeffSum _ _).1 hb
        subst hi
        obtain ⟨y, hy⟩ := y
        have hy' : y = g := Finset.mem_singleton.1 hy
        subst hy'
        rfl
      have hj : j g ≠ 0 := (map_ne_zero j).2 hg
      exact (mul_eq_zero.1 hr').resolve_right hj
    have hle := trdegLeCard_3 lam s0 h0 hNeInProof
    have hgeImpl := trdegBound_24 j
    have ht := hs.trdeg
    rw [hc.1] at hgeImpl
    have key : ((Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) : ℕ) : Cardinal) ≤
        ((Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) - 1 : ℕ) : Cardinal) := by
      rw [← ht, Fintype.card_fin, add_comm]
      exact hgeImpl.trans hle
    have keyImpl := Nat.cast_le.1 key
    have hp : 0 < Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) := Fintype.card_pos_iff.2 ⟨s0⟩
    omega
  · rfl
theorem mapZeroEq_5 {k k' E F : Type} [Field k] [Field k'] [Field E] [Field F] [Algebra k E]
    [Algebra k' F] (j : E → F) (hj0 : j 0 = 0) (hj : ∀ x, x ≠ 0 → j x ≠ 0) (w : PlaceImpl k' F) (v : PlaceImpl k E)
    (h : ∀ x, w.valuationIdentity (j x) = v.valuationIdentity x) (x : E) : w.val (j x) = v.val x := by
  by_cases hx : x = 0
  · subst hx
    rw [hj0, map_zero, map_zero]
  · rw [w.aevalEqC (hj x hx), v.aevalEqC hx, h]

theorem imageIdentity_16 {k k' E F : Type} [Field k] [Field k'] [Field E] [Field F] [Algebra k E]
    [Algebra k' F] (j : E → F) (hj0 : j 0 = 0) (hj : ∀ x, x ≠ 0 → j x ≠ 0) (w : PlaceImpl k' F) (v : PlaceImpl k E)
    (h : ∀ x, w.valuationIdentity (j x) = v.valuationIdentity x) (a : Finset E) : valuationEqOne_2 w (a.image j) = valuationEqOne_2 v a := by
  unfold valuationEqOne_2
  rw [Finset.sup_image]
  congr 1
  exact Finset.sup_congr rfl fun x _ => mapZeroEq_5 j hj0 hj w v h x

theorem vIdentity_72 (v v' : PlaceImpl κ Φ) (h : ∀ x, v.valuationIdentity x = v'.valuationIdentity x) : v = v' :=
  PlaceImpl.ext (Valuation.ext (mapZeroEq_5 (fun x : Φ => x) rfl (fun _ hx => hx) v v' h))

theorem sumIdentity_730 {α : Type} (f : α → ℤ) (s : Set α) (h : Function.support f ⊆ s) :
    ∑ᶠ i, f i = ∑ᶠ i : s, f i := by
  rw [finsum_set_coe_eq_finsum_mem, ← finsum_mem_inter_support f s, Set.inter_eq_right.2 h,
    finsum_mem_support]

theorem placeIdentity_9 (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (ha : PlaceWithZeroCondition a) (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) :
    {v : PlaceImpl κ Φ | wt l v ≠ 0 ∧ valuationEqOne_2 v a ≠ 0}.Finite ∧
      (trdegSSup κ (a :: l) : ℤ) = ∑ᶠ v : PlaceImpl κ Φ, (wt l v : ℤ) * valuationEqOne_2 v a := by
  obtain ⟨L, _, _, j, lam, hs⟩ := existsLamToRingHom (κ := κ) (Φ := Φ) (σ := Σ i : Fin l.length, (l.get i))
    (ι := Fin l.length) Sigma.fst (fun s => (s.2 : Φ)) (by
      intro i
      obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩)
  have hL : GroundBasisCondition l (Sigma.fst : (Σ i : Fin l.length, (l.get i)) → Fin l.length) (fun s => (s.2 : Φ)) := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨i', ⟨y', hy'⟩⟩, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      subst hi
      exact Finset.mem_coe.2 hy'
    · intro hy
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, rfl⟩
  have happ := trdegSSupIdentity (l' := [a]) hl (by simpa using ha) hL
    (by rw [ht, List.length_singleton, add_comm]) hs
  simp only [List.singleton_append, List.map_cons, List.map_nil] at happ
  obtain ⟨evalIdentity_27, -, hind⟩ := hs.essFiniteTypeEqTrdeg
  have key : AlgebraicIndependent κ lam ↔ Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := by
    rw [hind, Fintype.card_fin, ht, Nat.cast_add, Nat.cast_one, add_comm ((l.length : ℕ) : Cardinal) 1,
      Cardinal.add_nat_inj]
  by_cases hi : AlgebraicIndependent κ lam
  swap
  · have hw0 : ∀ v : PlaceImpl κ Φ, wt l v = 0 := fun v => by
      by_contra hvImpl
      exact hi (hs.algebraicIndependentIdentity hl hL v hvImpl).1
    refine ⟨by simp [hw0], ?_⟩
    have hNeInProof : Algebra.trdeg (adjoin κ (Set.range lam)) L ≠ (([a.image j]).length : Cardinal) := by
      rw [List.length_singleton, Nat.cast_one]
      exact fun h1 => hi (key.2 h1)
    rw [happ, valueEqZero_1050 hNeInProof]
    simp [hw0]
  have hK1 : Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := key.1 hi
  have : CharZero (adjoin κ (Set.range lam)) :=
    charZero_of_injective_algebraMap (algebraMap κ (adjoin κ (Set.range lam))).injective
  have : Algebra.EssFiniteType (adjoin κ (Set.range lam)) L := evalIdentity_27
  have addBoundCls : PlaceWithZeroCondition (a.image j) := by
    obtain ⟨y, hy, hy0⟩ := ha
    exact ⟨j y, Finset.mem_image_of_mem _ hy, (map_ne_zero j).2 hy0⟩
  obtain ⟨hfin, hsum⟩ := placeIdentity_6 (κ := adjoin κ (Set.range lam)) (Φ := L) hK1 addBoundCls
  have hP : ∀ (w : PlaceImpl (adjoin κ (Set.range lam)) L) (v : PlaceImpl κ Φ), (∀ x, w.valuationIdentity (j x) = v.valuationIdentity x) →
      valuationEqOne_2 w (a.image j) = valuationEqOne_2 v a := fun w v h =>
    imageIdentity_16 (⇑j) (map_zero j) (fun x hx => (map_ne_zero j).2 hx) w v h a
  have hex : ∀ w : PlaceImpl (adjoin κ (Set.range lam)) L, valuationEqOne_2 w (a.image j) ≠ 0 → ∃ x, w.valuationIdentity (j x) ≠ 0 := by
    intro w hw
    obtain ⟨y, hy, -, hyo⟩ := existsFinsuppSingle w addBoundCls
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, by rw [hyo]; exact neg_ne_zero.2 hw⟩
  have hplImpl := fun (w : {w : PlaceImpl (adjoin κ (Set.range lam)) L | valuationEqOne_2 w (a.image j) ≠ 0}) =>
    hs.surjectiveIffValuation hl hL ht hi w.1 (hex w.1 w.2)
  let e : {w : PlaceImpl (adjoin κ (Set.range lam)) L | valuationEqOne_2 w (a.image j) ≠ 0} →
      {v : PlaceImpl κ Φ | wt l v ≠ 0 ∧ valuationEqOne_2 v a ≠ 0} := fun w =>
    ⟨(hplImpl w).choose, by
      obtain ⟨h1, h2, -⟩ := (hplImpl w).choose_spec
      exact ⟨h1, by rw [← hP w.1 _ h2]; exact w.2⟩⟩
  have hinj : Function.Injective e := by
    intro w1Impl w2Impl heq
    have h12 : (hplImpl w1Impl).choose = (hplImpl w2Impl).choose := congrArg Subtype.val heq
    obtain ⟨-, -, u1⟩ := (hplImpl w1Impl).choose_spec
    obtain ⟨-, memComplSingletonIff_2, -⟩ := (hplImpl w2Impl).choose_spec
    apply Subtype.ext
    refine (u1 w2Impl.1 fun x => ?_).symm
    rw [h12]
    exact memComplSingletonIff_2 x
  have hsurj : Function.Surjective e := by
    intro v
    obtain ⟨-, w, hw, -⟩ := hs.algebraicIndependentIdentity hl hL v.1 v.2.1
    have hwS : valuationEqOne_2 w (a.image j) ≠ 0 := by rw [hP w v.1 hw]; exact v.2.2
    refine ⟨⟨w, hwS⟩, Subtype.ext ?_⟩
    obtain ⟨-, h2, -⟩ := (hplImpl ⟨w, hwS⟩).choose_spec
    exact vIdentity_72 _ _ fun x => by rw [← h2 x, hw x]
  have : Finite {w : PlaceImpl (adjoin κ (Set.range lam)) L | valuationEqOne_2 w (a.image j) ≠ 0} := hfin.to_subtype
  refine ⟨Set.finite_coe_iff.1 (Finite.of_surjective e hsurj), ?_⟩
  rw [happ, hsum,
    sumIdentity_730 _ {w : PlaceImpl (adjoin κ (Set.range lam)) L | valuationEqOne_2 w (a.image j) ≠ 0}
      (fun w hw => right_ne_zero_of_mul hw),
    sumIdentity_730 _ {v : PlaceImpl κ Φ | wt l v ≠ 0 ∧ valuationEqOne_2 v a ≠ 0}
      (fun v hvImpl => ⟨Nat.cast_ne_zero.1 (left_ne_zero_of_mul hvImpl), right_ne_zero_of_mul hvImpl⟩)]
  refine finsum_eq_of_bijective e ⟨hinj, hsurj⟩ fun w => ?_
  obtain ⟨h1, h2, u⟩ := (hplImpl w).choose_spec
  obtain ⟨-, w', hw', hfr⟩ := hs.algebraicIndependentIdentity hl hL (hplImpl w).choose h1
  have hAsIdealEqHw := u w' hw'
  subst hAsIdealEqHw
  show (Module.finrank (adjoin κ (Set.range lam)) (MeasureSubgroupEquivCondition w.1) : ℤ) * valuationEqOne_2 w.1 (a.image j) =
    (wt l (hplImpl w).choose : ℤ) * valuationEqOne_2 (hplImpl w).choose a
  rw [hfr, hP w.1 _ h2]
theorem mulMemMulMulNeZero (a b : Finset Φ) (ha : PlaceWithZeroCondition a) (hb : PlaceWithZeroCondition b) : PlaceWithZeroCondition (a * b) := by
  obtain ⟨x, hx, hx0⟩ := ha
  obtain ⟨y, hy, hy0⟩ := hb
  exact ⟨x * y, Finset.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩
theorem mulEqAdd_187 (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (ha : PlaceWithZeroCondition a) (hb : PlaceWithZeroCondition b) :
    trdegSSup κ (a * b :: l) = trdegSSup κ (a :: l) + trdegSSup κ (b :: l) := by
  have hab : PlaceWithZeroCondition (a * b) := mulMemMulMulNeZero a b ha hb
  by_cases ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)
  · obtain ⟨fab, hPowIdentity_97⟩ := placeIdentity_9 hl hab ht
    obtain ⟨fa, singleIdentity⟩ := placeIdentity_9 hl ha ht
    obtain ⟨fb, evalIdentity⟩ := placeIdentity_9 hl hb ht
    have mulBoundInProof : (Function.support fun v : PlaceImpl κ Φ => (wt l v : ℤ) * valuationEqOne_2 v a).Finite := by
      refine fa.subset ?_
      intro v hvImpl
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hvImpl
      exact ⟨by exact_mod_cast hvImpl.1, hvImpl.2⟩
    have constantCoeffEqAdd : (Function.support fun v : PlaceImpl κ Φ => (wt l v : ℤ) * valuationEqOne_2 v b).Finite := by
      refine fb.subset ?_
      intro v hvImpl
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hvImpl
      exact ⟨by exact_mod_cast hvImpl.1, hvImpl.2⟩
    have key : (trdegSSup κ (a * b :: l) : ℤ) = trdegSSup κ (a :: l) + trdegSSup κ (b :: l) := by
      rw [hPowIdentity_97, singleIdentity, evalIdentity, ← finsum_add_distrib mulBoundInProof constantCoeffEqAdd]
      refine finsum_congr fun v => ?_
      rw [(powLeMax_11 v ha hb).2, mul_add]
    exact_mod_cast key
  · have h1 : ∀ c : Finset Φ, trdegSSup κ (c :: l) = 0 := fun c =>
      valueEqZero_1050 (by simpa [List.length_cons] using ht)
    rw [h1, h1, h1]
theorem valuationIdentityIdentity_137 (v : PlaceImpl κ Φ) (g : Φ) : valuationEqOne_2 v ({g} : Finset Φ) = -v.valuationIdentity g := by
  simp [valuationEqOne_2, PlaceImpl.valuationIdentity]

theorem placeEqZero_4 (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (g : Φ) :
    {v : PlaceImpl κ Φ | wt l v ≠ 0 ∧ v.valuationIdentity g ≠ 0}.Finite ∧ ∑ᶠ v : PlaceImpl κ Φ, (wt l v : ℤ) * v.valuationIdentity g = 0 := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  · have hT : PlaceWithZeroCondition ({g} : Finset Φ) := ⟨g, Finset.mem_singleton_self g, hg0⟩
    obtain ⟨hf, hs⟩ := placeIdentity_9 hl hT ht
    rw [valueEqZero_1166] at hs
    simp only [valuationIdentityIdentity_137, ne_eq, neg_eq_zero, mul_neg, Nat.cast_zero] at hf hs
    refine ⟨hf, ?_⟩
    rw [finsum_neg_distrib] at hs
    linarith

theorem mulBoundInProof_332 (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (ha : PlaceWithZeroCondition a) (hb : PlaceWithZeroCondition b) (p q : ℕ) (g : Φ)
    (h : ∀ v : PlaceImpl κ Φ, p * valuationEqOne_2 v a ≤ q * valuationEqOne_2 v b + v.valuationIdentity g) : p * trdegSSup κ (a :: l) ≤ q * trdegSSup κ (b :: l) := by
  by_cases ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)
  · obtain ⟨hfaImpl, hsa⟩ := placeIdentity_9 hl ha ht
    obtain ⟨hfb, hsbImpl⟩ := placeIdentity_9 hl hb ht
    obtain ⟨hfg, hsg⟩ := placeEqZero_4 hl ht g
    let S := (hfaImpl.union (hfb.union hfg)).toFinset
    have hToSubringIff : ∀ v : PlaceImpl κ Φ, (wt l v ≠ 0 ∧ valuationEqOne_2 v a ≠ 0) ∨ (wt l v ≠ 0 ∧ valuationEqOne_2 v b ≠ 0) ∨
        (wt l v ≠ 0 ∧ v.valuationIdentity g ≠ 0) → v ∈ S := fun v hvImpl => by
      rw [Set.Finite.mem_toFinset]; exact hvImpl
    have sub : ∀ f : PlaceImpl κ Φ → ℤ, (∀ v, f v ≠ 0 → v ∈ S) → ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
      finsum_eq_sum_of_support_subset f (fun v hvImpl => Finset.mem_coe.2 (hf v hvImpl))
    have singleIdentity : ∑ᶠ v : PlaceImpl κ Φ, (wt l v : ℤ) * valuationEqOne_2 v a = ∑ v ∈ S, (wt l v : ℤ) * valuationEqOne_2 v a :=
      sub _ fun v hvImpl => hToSubringIff v (Or.inl ⟨by exact_mod_cast left_ne_zero_of_mul hvImpl, right_ne_zero_of_mul hvImpl⟩)
    have evalIdentity : ∑ᶠ v : PlaceImpl κ Φ, (wt l v : ℤ) * valuationEqOne_2 v b = ∑ v ∈ S, (wt l v : ℤ) * valuationEqOne_2 v b :=
      sub _ fun v hvImpl => hToSubringIff v (Or.inr (Or.inl ⟨by exact_mod_cast left_ne_zero_of_mul hvImpl, right_ne_zero_of_mul hvImpl⟩))
    have eg : ∑ᶠ v : PlaceImpl κ Φ, (wt l v : ℤ) * v.valuationIdentity g = ∑ v ∈ S, (wt l v : ℤ) * v.valuationIdentity g :=
      sub _ fun v hvImpl => hToSubringIff v (Or.inr (Or.inr ⟨by exact_mod_cast left_ne_zero_of_mul hvImpl, right_ne_zero_of_mul hvImpl⟩))
    have hg' : ∑ v ∈ S, (wt l v : ℤ) * v.valuationIdentity g = 0 := by rw [← eg]; exact hsg
    have key : ((p * trdegSSup κ (a :: l) : ℕ) : ℤ) ≤ ((q * trdegSSup κ (b :: l) : ℕ) : ℤ) := by
      push_cast
      rw [hsa, hsbImpl, singleIdentity, evalIdentity, Finset.mul_sum, Finset.mul_sum]
      calc ∑ v ∈ S, (p : ℤ) * ((wt l v : ℤ) * valuationEqOne_2 v a)
          ≤ ∑ v ∈ S, ((q : ℤ) * ((wt l v : ℤ) * valuationEqOne_2 v b) + (wt l v : ℤ) * v.valuationIdentity g) :=
            Finset.sum_le_sum fun v _ => by
              have hw : (0 : ℤ) ≤ wt l v := Nat.cast_nonneg _
              have := mul_le_mul_of_nonneg_left (h v) hw
              linarith
        _ = ∑ v ∈ S, (q : ℤ) * ((wt l v : ℤ) * valuationEqOne_2 v b) := by rw [Finset.sum_add_distrib, hg', add_zero]
    exact_mod_cast key
  · have h1 : trdegSSup κ (a :: l) = 0 := valueEqZero_1050 (by rw [List.length_cons]; exact ht)
    have h2 : trdegSSup κ (b :: l) = 0 := valueEqZero_1050 (by rw [List.length_cons]; exact ht)
    simp [h1, h2]
theorem replicateIdentity_3 (n : ℕ) : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero K]
    [Algebra.EssFiniteType K F] (a : Finset F), PlaceWithZeroCondition a → Algebra.trdeg K F = n → algebraicIndependentEqZero K (placeWithZero a) = n →
    0 < trdegSSup K (List.replicate n a) := by
  induction n with
  | zero =>
    intro K F _ _ _ _ _ a ha ht h
    rw [List.replicate_zero, finrankIdentity_110]
    have : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.mp (by simpa using ht)
    have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := K) (E := F)
    exact Module.finrank_pos
  | succ t ih =>
    intro K F _ _ _ _ _ a ha ht h
    letI : Unique (Fin [a].length) := inferInstanceAs (Unique (Fin 1))
    have hx : ∀ i, ∃ s, (fun _ : a => (0 : Fin [a].length)) s = i ∧ (fun s : a => (s : F)) s ≠ 0 := by
      intro i
      obtain ⟨x, hx, hx0⟩ := ha
      exact ⟨⟨x, hx⟩, Subsingleton.elim _ _, hx0⟩
    obtain ⟨L, _, _, j, lam, hs⟩ := existsLamToRingHom (κ := K) (fun _ : a => (0 : Fin [a].length))
      (fun s : a => (s : F)) hx
    have evalIdentity_27 := hs.essFiniteTypeEqTrdeg
    have hind : AlgebraicIndependent K lam := hs.pEqZero (by
      change algebraicIndependentEqZero K (placeWithZero a) ≠ 0
      rw [h]; exact_mod_cast Nat.succ_ne_zero t)
    have eNNRealOfReal_9 : Algebra.trdeg (adjoin K (Set.range lam)) L = t := by
      have e := evalIdentity_27.2.2.mp hind
      rw [ht] at e
      simp only [Fintype.card_unique, Nat.cast_one, Nat.cast_succ, Nat.cast_zero, zero_add] at e
      exact Cardinal.add_one_inj.mp e
    have hlist : GroundBasisCondition [a] (fun _ : a => (0 : Fin [a].length)) (fun s : a => (s : F)) := by
      intro i
      have hi : [a].get i = a := by rw [Subsingleton.elim i 0]; rfl
      rw [hi]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨s, -, rfl⟩; exact s.2
      · intro hy; exact ⟨⟨y, hy⟩, Subsingleton.elim _ _, rfl⟩
    have happ := trdegSSupIdentity (l' := List.replicate t a) (by simpa using ha)
      (by intro c hc; rw [List.eq_of_mem_replicate hc]; exact ha) hlist (by rw [ht]; simp) hs
    rw [List.replicate_succ', happ, List.map_replicate]
    have : CharZero (adjoin K (Set.range lam)) :=
      charZero_of_injective_algebraMap (algebraMap K (adjoin K (Set.range lam))).injective
    have := evalIdentity_27.1
    obtain ⟨x0, hx0, hNeInProof⟩ := ha
    refine ih (adjoin K (Set.range lam)) L (a.image j) ⟨j x0, Finset.mem_image_of_mem _ hx0, (map_ne_zero j).mpr hNeInProof⟩
      eNNRealOfReal_9 ?_
    rw [hs.adjoinEqTrdeg_4 hx (by rw [h, ht]), eNNRealOfReal_9]

theorem replicatePos (ha : PlaceWithZeroCondition a) (ht : Algebra.trdeg κ Φ = t) (h : algebraicIndependentEqZero κ (placeWithZero a) = t) :
    0 < trdegSSup κ (List.replicate t a) :=
  replicateIdentity_3 t κ Φ a ha ht h
theorem imageIff_3 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (c : Finset Φ) :
    PlaceWithZeroCondition (c.image φ) ↔ PlaceWithZeroCondition c := by
  unfold PlaceWithZeroCondition
  constructor
  · rintro ⟨_, hy, h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, fun h' => h (by rw [h', map_zero])⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨φ x, Finset.mem_image_of_mem _ hx, (map_ne_zero φ).2 h⟩

theorem trdegIdentity_32 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < finrankLeMinpoly φ) :
    Algebra.trdeg κ L = Algebra.trdeg κ Φ := by
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  rw [← trdeg_add_eq κ φ.fieldRange (A := L), trdeg_eq_zero (R := φ.fieldRange) (A := L), add_zero]
  exact ((AlgEquiv.ofInjectiveField φ).trans (Subalgebra.equivOfEq _ _ (by ext; simp))).trdeg_eq.symm

theorem subfieldIdentity_48 {L σ ι : Type} [Field L] [Fintype σ] [Fintype ι] (j : Φ →+* L) (π : σ → ι)
    (x : σ → Φ) (lam : σ → L) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) (hrel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0) :
    Subfield.closure (Set.range j ∪ Set.range lam) =
      Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨s, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · by_cases hs : s ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hs
        have hsum := hrel i
        have hmem : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
        rw [← Finset.add_sum_erase _ _ hmem] at hsum
        have hx : j (x (b i)) ≠ 0 := (map_ne_zero j).mpr (hb i).2
        have heq : lam (b i) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
            lam s * j (x s)) * (j (x (b i)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hx]
          linear_combination hsum
        rw [heq]
        refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.sum_mem _ fun s hs => ?_))
          (Subfield.inv_mem _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        apply Subfield.subset_closure
        right
        refine ⟨⟨s, ?_⟩, rfl⟩
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨hNeInProof, hpi⟩ := hs
        rw [(hb k).1] at hpi
        exact hNeInProof (hpi ▸ rfl)
      · exact Subfield.subset_closure (Or.inr ⟨⟨s, hs⟩, rfl⟩)
  · apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem subfieldIdentity_44 {L L2 C : Type} [Field L] [Field L2] [Algebra κ L] [Algebra κ L2]
    (φ : Φ →ₐ[κ] L) (j' : L →ₐ[κ] L2) (μ : C → L2)
    (hind : AlgebraicIndependent j'.toRingHom.fieldRange μ)
    (hgen : Subfield.closure (Set.range j'.toRingHom ∪ Set.range μ) = ⊤) :
    Subfield.relfinrank (Subfield.closure (((j'.toRingHom.comp φ.toRingHom).fieldRange : Set L2) ∪ Set.range μ)) ⊤
      = finrankLeMinpoly φ := by
  have h1 := subfieldEqRelfinrank (j'.toRingHom.comp φ.toRingHom).fieldRange j'.toRingHom.fieldRange
    (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩) μ hind
  rw [RingHom.coe_fieldRange j'.toRingHom, hgen] at h1
  rw [h1, ← RingHom.map_fieldRange, RingHom.fieldRange_eq_map j'.toRingHom, Subfield.relfinrank_map_map,
    Subfield.relfinrank_top_right]
  rfl

theorem relfinrankEqFinrank {L2 σ : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (hMap_321 : σ → M) :
    relfinrank (adjoin κ (Set.range fun s => (hMap_321 s : L2))) M =
      Module.finrank (adjoin κ (Set.range hMap_321)) M := by
  rw [← relfinrank_top_right, ← relfinrank_map_map (adjoin κ (Set.range hMap_321)) ⊤ M.val, adjoin_map]
  congr 1
  · congr 1
    rw [← Set.range_comp]
    rfl
  · rw [← AlgHom.fieldRange_eq_map, fieldRange_val]

theorem algebraicIndependent_45 {L2 C : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (E : Subfield M)
    (F : Subfield L2) (hEF : ∀ y ∈ E, (y : L2) ∈ F) (μ : C → M)
    (h : AlgebraicIndependent F (fun c => (μ c : L2))) : AlgebraicIndependent E μ := by
  rw [algebraicIndependent_iff]
  intro p hp
  let ψ : E →+* F := ((M.val.toRingHom).comp E.subtype).codRestrict _ (fun y => hEF y y.2)
  have hψ : (algebraMap F L2).comp ψ = M.val.toRingHom.comp (algebraMap E M) := by ext; rfl
  have h1 : MvPolynomial.aeval (fun c => (μ c : L2)) (MvPolynomial.map ψ p) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hψ]
    have h2 := MvPolynomial.hom_eval₂ p (algebraMap E M) M.val.toRingHom μ
    rw [← MvPolynomial.aeval_def, hp, map_zero] at h2
    exact h2.symm
  exact MvPolynomial.map_injective ψ ψ.injective (by rw [algebraicIndependent_iff.1 h _ h1, map_zero])

theorem subfieldEqTop_6 {L2 : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (S : Set M)
    (hS : Subfield.closure (Subtype.val '' S) = M.toSubfield) : Subfield.closure S = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  have hy : (y : L2) ∈ Subfield.closure ((M.val.toRingHom) '' S) := by
    rw [show (⇑M.val.toRingHom '' S) = Subtype.val '' S from rfl, hS]
    exact y.2
  rw [← RingHom.map_field_closure] at hy
  obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.1 hy
  have : z = y := Subtype.ext hzy
  rw [← this]
  exact hz

theorem toRingHomEqFinrank_2 {L L2 σ ι : Type} [Field L] [Field L2] [Algebra κ L] [Algebra κ L2] [Fintype σ]
    [Fintype ι] (φ : Φ →ₐ[κ] L) (j' : L →ₐ[κ] L2) (π : σ → ι) (x : σ → Φ) (mvPolynomialInProof_1020 : σ → L2) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0)
    (hrel : ∀ i, ∑ s with π s = i, mvPolynomialInProof_1020 s * j' (φ (x s)) = 0)
    (hind : AlgebraicIndependent j'.toRingHom.fieldRange (fun s : {s // s ∉ Set.range b} => mvPolynomialInProof_1020 s))
    (hgen : Subfield.closure (Set.range j'.toRingHom ∪ Set.range fun s : {s // s ∉ Set.range b} => mvPolynomialInProof_1020 s) = ⊤) :
    ∃ (M : IntermediateField κ L2) (hValuationSubringGtPowerSeries : Φ →ₐ[κ] M) (hMap_321 : σ → M), SubMatrixRelEqCases hValuationSubringGtPowerSeries.toRingHom π x hMap_321 ∧
      Module.finrank (adjoin κ (Set.range mvPolynomialInProof_1020)) L2 = finrankLeMinpoly φ * Module.finrank (adjoin κ (Set.range hMap_321)) M := by
  set j : Φ →+* L2 := j'.toRingHom.comp φ.toRingHom with hj
  set μ : {s // s ∉ Set.range b} → L2 := fun s => mvPolynomialInProof_1020 s with hμ
  set M0 : Subfield L2 := Subfield.closure ((j.fieldRange : Set L2) ∪ Set.range μ) with hM0Impl
  have hJLeM : ∀ a, j a ∈ M0 := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  have hByIdentity_703 : ∀ s, mvPolynomialInProof_1020 s ∈ M0 := by
    intro s
    have hc := subfieldIdentity_48 j π x mvPolynomialInProof_1020 b hb hrel
    rw [hM0Impl, RingHom.coe_fieldRange, ← hc]
    exact Subfield.subset_closure (Or.inr ⟨s, rfl⟩)
  have hκ : ∀ c : κ, algebraMap κ L2 c ∈ M0 := by
    intro c
    have : algebraMap κ L2 c = j (algebraMap κ Φ c) := by simp [hj]
    rw [this]; exact hJLeM _
  set M : IntermediateField κ L2 := M0.toIntermediateField hκ with hM
  let hValuationSubringGtPowerSeries : Φ →ₐ[κ] M := (j'.comp φ).codRestrict M.toSubalgebra (fun a => hJLeM a)
  let hMap_321 : σ → M := fun s => ⟨mvPolynomialInProof_1020 s, hByIdentity_703 s⟩
  have hj3Impl : ∀ a, ((hValuationSubringGtPowerSeries a : M) : L2) = j a := fun a => rfl
  refine ⟨M, hValuationSubringGtPowerSeries, hMap_321, ?_, ?_⟩
  · refine (lamIff_3 b hb).2 ⟨?_, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      simpa [hMap_321, hj3Impl, j] using hrel i
    · exact algebraicIndependent_45 M _ j'.toRingHom.fieldRange (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩) _ hind
    · apply subfieldEqTop_6
      have e : Subtype.val '' (Set.range hValuationSubringGtPowerSeries.toRingHom ∪ Set.range fun s : {s // s ∉ Set.range b} => hMap_321 s) =
          (j.fieldRange : Set L2) ∪ Set.range μ := by
        rw [Set.image_union, RingHom.coe_fieldRange]
        congr 1
        · ext y
          simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
            exact ⟨a, rfl⟩
          · rintro ⟨a, rfl⟩
            exact ⟨_, ⟨a, rfl⟩, rfl⟩
        · ext y
          simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
            exact ⟨a, rfl⟩
          · rintro ⟨a, rfl⟩
            exact ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [e]
      rfl
  · have hKM : adjoin κ (Set.range mvPolynomialInProof_1020) ≤ M := adjoin_le_iff.2 (by rintro _ ⟨s, rfl⟩; exact hByIdentity_703 s)
    rw [← relfinrank_mul_finrank_top hKM]
    have h2 : Module.finrank M L2 = finrankLeMinpoly φ := by
      rw [← relfinrank_top_right, IntermediateField.relfinrank, IntermediateField.top_toSubfield]
      exact subfieldIdentity_44 φ j' μ hind hgen
    have h3 := relfinrankEqFinrank M hMap_321
    rw [h2, mul_comm]
    congr 1

theorem imageEqMul_3 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < finrankLeMinpoly φ) :
    trdegSSup κ (l.map (Finset.image φ)) = finrankLeMinpoly φ * trdegSSup κ l := by
  have htrImpl := trdegIdentity_32 φ hφ
  have hlen : (l.map (Finset.image φ)).length = l.length := List.length_map _
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, PlaceWithZeroCondition c
  swap
  · have h1 : trdegSSup κ l = 0 := by unfold trdegSSup; exact ite_eq_right_iff.2 fun h => absurd h hc
    have h2 : trdegSSup κ (l.map (Finset.image φ)) = 0 := by
      unfold trdegSSup
      refine ite_eq_right_iff.2 fun  hh => absurd hh ?_
      rintro ⟨h3, h4⟩
      apply hc
      refine ⟨by rw [← htrImpl, h3, hlen], fun c hc' => (imageIff_3 φ c).1 (h4 _ (List.mem_map_of_mem hc'))⟩
    rw [h1, h2, mul_zero]
  obtain ⟨ht, hl⟩ := hc
  have hl' : ∀ c ∈ l.map (Finset.image φ), PlaceWithZeroCondition c := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact (imageIff_3 φ d).2 (hl d hd)
  let σ := Σ i : Fin l.length, l.get i
  let π : σ → Fin l.length := Sigma.fst
  let x : σ → Φ := fun s => (s.2 : Φ)
  let π' : σ → Fin (l.map (Finset.image φ)).length := fun s => Fin.cast hlen.symm s.1
  let x' : σ → L := fun s => φ (s.2 : Φ)
  have hsecImpl : ∀ i : Fin l.length, ∃ s : σ, π s = i ∧ x s ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  choose b hb using hsecImpl
  let b' : Fin (l.map (Finset.image φ)).length → σ := fun i => b (Fin.cast hlen i)
  have hb' : ∀ i, π' (b' i) = i ∧ x' (b' i) ≠ 0 := by
    intro i
    refine ⟨?_, (map_ne_zero φ).2 (hb _).2⟩
    show Fin.cast hlen.symm (π (b (Fin.cast hlen i))) = i
    rw [(hb _).1]
    simp
  have hrange : Set.range b' = Set.range b :=
    Function.Surjective.range_comp (fun i => ⟨Fin.cast hlen.symm i, by simp⟩) b
  obtain ⟨L2, _, _, j', mvPolynomialInProof_1020, hS'⟩ := existsLamToRingHom (κ := κ) π' x' (fun i => ⟨b' i, hb' i⟩)
  have hReplicateEqBy : GroundBasisCondition l π x := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨k, z⟩, hs, rfl⟩
      change k = i at hs
      subst hs
      exact z.2
    · intro hy
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, rfl⟩
  have hImageEqBy_4 : GroundBasisCondition (l.map (Finset.image φ)) π' x' := by
    intro i
    ext y
    have hg : (l.map (Finset.image φ)).get i = (l.get (Fin.cast hlen i)).image φ := by simp
    rw [hg, Finset.coe_image]
    constructor
    · rintro ⟨⟨k, z⟩, hs, rfl⟩
      change Fin.cast hlen.symm k = i at hs
      subst hs
      exact ⟨z, by simpa using z.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨Fin.cast hlen i, ⟨a, ha⟩⟩, by simp [π'], rfl⟩
  rw [trdegSSupEqFinrank hl' (by rw [htrImpl, ht, hlen]) hImageEqBy_4 hS']
  obtain ⟨hEvalIdentity_2, linearIndependentInProof_55, hgen'⟩ := (lamIff_3 b' hb').1 hS'
  rw [hrange] at linearIndependentInProof_55 hgen'
  have hrel : ∀ i, ∑ s with π s = i, mvPolynomialInProof_1020 s * j' (φ (x s)) = 0 := by
    intro i
    have := hEvalIdentity_2 (Fin.cast hlen.symm i)
    convert this using 2
    ext s
    simp [π', π, Fin.ext_iff]
  obtain ⟨M, hValuationSubringGtPowerSeries, hMap_321, frameInProof_2, hfin⟩ := toRingHomEqFinrank_2 φ j' π x mvPolynomialInProof_1020 b hb
    (by intro i; convert hrel i) linearIndependentInProof_55 hgen'
  rw [hfin, trdegSSupEqFinrank hl ht hReplicateEqBy frameInProof_2]
theorem finiteDimensionalSubfield {M σ : Type} [Field M] [Algebra κ M] (lam : σ → M) [Finite σ]
    (hM : FiniteDimensional (adjoin κ (Set.range lam)) M) (subfieldInProof_4 : IntermediateField κ M) :
    FiniteDimensional subfieldInProof_4 (algebraicClosure subfieldInProof_4 M) := by
  obtain ⟨s', hμ⟩ := exists_isTranscendenceBasis subfieldInProof_4 M
  set μ : s' → M := fun i => (i : M) with fractionalIdeal_5
  set colIdentityMemValuationSubring : IntermediateField subfieldInProof_4 M := adjoin subfieldInProof_4 (Set.range μ) with hP1
  have halg : Algebra.IsAlgebraic colIdentityMemValuationSubring M := hμ.isAlgebraic_field
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := adjoin κ (Set.range lam)) (M := M)
  set G : Set M := Set.range lam ∪ Set.range b with hGdef
  have hFiniteRangeIdentity : G.Finite := (Set.finite_range lam).union (Set.finite_range b)
  have hAdjoinEqTop_8 : adjoin colIdentityMemValuationSubring G = ⊤ := by
    refine eq_top_iff.2 fun m hm0 => ?_
    clear hm0
    have hA : ∀ c : adjoin κ (Set.range lam), (c : M) ∈ adjoin colIdentityMemValuationSubring G := by
      intro c
      have hle : adjoin κ (Set.range lam) ≤ ((adjoin colIdentityMemValuationSubring G).restrictScalars subfieldInProof_4).restrictScalars κ := by
        rw [adjoin_le_iff]
        intro z hz
        exact subset_adjoin colIdentityMemValuationSubring G (Or.inl hz)
      exact hle c.2
    have hm : m ∈ Submodule.span (adjoin κ (Set.range lam)) (Set.range b) := by rw [hb]; trivial
    induction hm using Submodule.span_induction with
    | mem z hz => exact subset_adjoin colIdentityMemValuationSubring G (Or.inr hz)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c z _ hz =>
      rw [Algebra.smul_def]
      exact mul_mem (hA c) hz
  have : Finite G := hFiniteRangeIdentity.to_subtype
  have hfd : FiniteDimensional colIdentityMemValuationSubring (adjoin colIdentityMemValuationSubring G) :=
    finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  rw [hAdjoinEqTop_8] at hfd
  have hfin : FiniteDimensional colIdentityMemValuationSubring M := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hi' : AlgebraicIndependent (algebraicClosure subfieldInProof_4 M) μ := hμ.1.algebraicClosure
  have key := subfieldEqRelfinrank (⊥ : IntermediateField subfieldInProof_4 M).toSubfield (algebraicClosure subfieldInProof_4 M).toSubfield
    (fun x hx => (bot_le : (⊥ : IntermediateField subfieldInProof_4 M) ≤ algebraicClosure subfieldInProof_4 M) hx) μ hi'
  have hclImpl : Subfield.closure (((⊥ : IntermediateField subfieldInProof_4 M).toSubfield : Set M) ∪ Set.range μ) =
      colIdentityMemValuationSubring.toSubfield := by
    rw [hP1, IntermediateField.adjoin_toSubfield]; rfl
  have hle : colIdentityMemValuationSubring.toSubfield ≤
      Subfield.closure (((algebraicClosure subfieldInProof_4 M).toSubfield : Set M) ∪ Set.range μ) := by
    rw [← hclImpl]
    exact Subfield.closure_mono (Set.union_subset_union_left _
      (fun x hx => (bot_le : (⊥ : IntermediateField subfieldInProof_4 M) ≤ algebraicClosure subfieldInProof_4 M) hx))
  rw [hclImpl] at key
  have hdvd := Subfield.relfinrank_dvd_finrank_top_of_le hle
  rw [key] at hdvd
  have hbot : (⊥ : IntermediateField subfieldInProof_4 M).toSubfield.relfinrank (algebraicClosure subfieldInProof_4 M).toSubfield =
      Module.finrank subfieldInProof_4 (algebraicClosure subfieldInProof_4 M) := IntermediateField.relfinrank_bot_left _
  rw [hbot] at hdvd
  change Module.finrank subfieldInProof_4 (algebraicClosure subfieldInProof_4 M) ∣ Module.finrank colIdentityMemValuationSubring M at hdvd
  have hpos : 0 < Module.finrank colIdentityMemValuationSubring M := Module.finrank_pos
  have hn0Impl : Module.finrank subfieldInProof_4 (algebraicClosure subfieldInProof_4 M) ≠ 0 := fun h0 => hpos.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn0Impl)


theorem essFiniteTypeInProof_5 {K M σ : Type} [Field K] [Field M] [Algebra κ K] [Algebra κ M] [Finite σ] (lam : σ → M)
    (hM : FiniteDimensional (adjoin κ (Set.range lam)) M) (f : K →ₐ[κ] M) : Algebra.EssFiniteType κ K := by
  set E : IntermediateField κ M := f.fieldRange with hBallIdentity_2
  have hfin : FinTrdeg κ M := ⟨⟨adjoin κ (Set.range lam), fg_adjoin_of_finite (Set.finite_range lam),
    Algebra.IsAlgebraic.of_finite _ _⟩⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ E
  set x' : s → M := fun i => ((i : E) : M) with truncateInProof_7
  have hx' : AlgebraicIndependent κ x' := hs.1.map' (f := E.val) Subtype.val_injective
  have : Finite s := finite_of_algebraicIndependent hx'
  set subfieldInProof_4 : IntermediateField κ M := adjoin κ (Set.range x') with hF0
  have hSubfieldEqBy_9 : subfieldInProof_4 ≤ E := by
    rw [hF0, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (i : E).2
  have hint : ∀ y ∈ E, IsIntegral subfieldInProof_4 y := by
    intro y hy
    have halg : IsAlgebraic (Algebra.adjoin κ (Set.range x')) y := by
      by_contra hNeInProof
      have h1 := (hx'.option_iff_transcendental y).2 hNeInProof
      have h2 : AlgebraicIndependent κ (fun o : Option s => o.elim (⟨y, hy⟩ : E) ((↑) : s → E)) := by
        refine AlgebraicIndependent.of_comp E.val ?_
        convert h1 using 1
        funext o
        cases o <;> rfl
      exact ((hs.1.option_iff_transcendental _).1 h2) (hs.isAlgebraic.isAlgebraic _)
    have h3 : IsAlgebraic subfieldInProof_4 y :=
      halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin κ _)
    exact h3.isIntegral
  have hC := finiteDimensionalSubfield lam hM subfieldInProof_4
  set E' : IntermediateField subfieldInProof_4 M := extendScalars hSubfieldEqBy_9 with hEImpl
  have hMvPolynomialIdentity_78 : E' ≤ algebraicClosure subfieldInProof_4 M := by
    intro y hy
    exact mem_algebraicClosure_iff.2 (hint y hy).isAlgebraic
  have : FiniteDimensional subfieldInProof_4 E' :=
    Module.Finite.of_injective (IntermediateField.inclusion hMvPolynomialIdentity_78).toLinearMap
      (IntermediateField.inclusion hMvPolynomialIdentity_78).injective
  have hEssFiniteTypeIffIdentity : E'.FG := essFiniteType_iff.mp inferInstance
  obtain ⟨u, hu⟩ := hEssFiniteTypeIffIdentity
  have hByIdentity_762 : E.FG := by
    refine ⟨(Set.finite_range x').toFinset ∪ u, ?_⟩
    have h1 : E = E'.restrictScalars κ := by rw [hEImpl, extendScalars_restrictScalars]
    have h2 := adjoin_adjoin_left (F := κ) (S := Set.range x') (u : Set M)
    rw [Finset.coe_union, Set.Finite.coe_toFinset, ← h2]
    exact (congrArg (restrictScalars κ) hu).trans h1.symm
  have : Algebra.EssFiniteType κ E := essFiniteType_iff.mpr hByIdentity_762
  let e : K ≃ₐ[κ] f.fieldRange := AlgEquiv.ofInjectiveField f
  exact Algebra.EssFiniteType.of_surjective e.symm.toAlgHom e.symm.surjective

theorem essFiniteTypeInProof_4 {K K' : Type} [Field K] [Field K'] [Algebra κ K] [Algebra κ K'] (ψ : K →ₐ[κ] K')
    (l₀ : List (Finset K')) (h : trdegSSup κ l₀ ≠ 0) : Algebra.EssFiniteType κ K := by
  unfold trdegSSup at h
  split_ifs at h with hc
  · have hmem : ∀ S : Set ℕ, sSup S ≠ 0 → sSup S ∈ S := by
      intro S hS
      by_cases hb : BddAbove S
      · rcases S.eq_empty_or_nonempty with rfl | hNeInProof
        · simp at hS
        · exact Nat.sSup_mem hNeInProof hb
      · exact absurd (Nat.sSup_of_not_bddAbove hb) hS
    obtain ⟨L, _, _, j, lam, -, hN⟩ := hmem _ h
    rw [← hN] at h
    have hK : FiniteDimensional (adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
    exact essFiniteTypeInProof_5 lam hK (j.comp ψ)
  · exact absurd rfl h

theorem polynomialIdentityIdentity_52 {K : Type} [Field K] [Algebra κ K] (w : PlaceImpl κ K) {y z : K}
    (hy : w.val y ≤ 1) (hz : w.val z ≤ 1) : polynomialIdentity w (y * z) = polynomialIdentity w y * polynomialIdentity w z := by
  have hy' : y ∈ valuationSubringInProof_12 w := (Valuation.mem_valuationSubring_iff _ _).2 hy
  have hz' : z ∈ valuationSubringInProof_12 w := (Valuation.mem_valuationSubring_iff _ _).2 hz
  have hyz : y * z ∈ valuationSubringInProof_12 w := mul_mem hy' hz'
  unfold polynomialIdentity
  rw [dif_pos hy', dif_pos hz', dif_pos hyz, ← map_mul]
  rfl

theorem polynomialIdentityEqOne_9 {K : Type} [Field K] [Algebra κ K] (w : PlaceImpl κ K) : polynomialIdentity w 1 = 1 := by
  have h1 : (1 : K) ∈ valuationSubringInProof_12 w := one_mem _
  unfold polynomialIdentity
  rw [dif_pos h1]
  exact map_one _

theorem powIdentity_1067 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : PlaceImpl κ L}
    {v : PlaceImpl κ Φ} {e : ℕ} (h : AlgebraMapIntermediateFieldCondition φ w v e) (x : Φ) : w.val (φ x) = v.val x ^ e := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, zero_pow h.1.ne']
  · have sumSubtypeAddSumSubtype_2 : φ x ≠ 0 := (map_ne_zero φ).2 hx
    rw [w.aevalEqC sumSubtypeAddSumSubtype_2, v.aevalEqC hx, h.2 x, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    ring

theorem imageEqMul_2 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : PlaceImpl κ L}
    {v : PlaceImpl κ Φ} {e : ℕ} (h : AlgebraMapIntermediateFieldCondition φ w v e) (c : Finset Φ) : valuationEqOne_2 w (c.image φ) = e * valuationEqOne_2 v c := by
  have hs : (c.image φ).sup w.val = c.sup v.val ^ e := by
    rw [Finset.sup_image]
    have hf : (w.val ∘ φ) = fun x => v.val x ^ e := funext (powIdentity_1067 φ h)
    rw [hf]
    rcases c.eq_empty_or_nonempty with rfl | hNeInProof
    · simp [zero_pow h.1.ne']
    · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup c hNeInProof v.val
      apply le_antisymm
      · apply Finset.sup_le
        intro y hy
        exact pow_le_pow_left' (Finset.le_sup (f := v.val) hy) e
      · rw [hxe]
        exact Finset.le_sup (f := fun x => v.val x ^ e) hx
  rw [valuationEqOne_2, valuationEqOne_2, hs, WithZero.log_pow, nsmul_eq_mul]

theorem gNeImage {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : PlaceImpl κ L} {v : PlaceImpl κ Φ} {e : ℕ}
    (h : AlgebraMapIntermediateFieldCondition φ w v e) (ψ : MeasureSubgroupEquivCondition v →ₐ[κ] MeasureSubgroupEquivCondition w) (hψ : ∀ x, ψ (polynomialIdentity v x) = polynomialIdentity w (φ x)) (c : Finset Φ) :
    ∃ g : MeasureSubgroupEquivCondition w, g ≠ 0 ∧ imagePolynomialIdentity w (c.image φ) = ((imagePolynomialIdentity v c).image ψ).image (g * ·) := by
  have hu0 : φ v.valuationIdentity_2 ≠ 0 := (map_ne_zero φ).2 v.valuationIdentityNeZero_2
  have hw0 : w.valuationIdentity_2 ≠ 0 := w.valuationIdentityNeZero_2
  have hunImpl : w.valuationIdentity_2 ^ ((e : ℤ) * valuationEqOne_2 v c) / φ v.valuationIdentity_2 ^ valuationEqOne_2 v c ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hw0) (zpow_ne_zero _ hu0)
  have hordImpl : w.valuationIdentity (w.valuationIdentity_2 ^ ((e : ℤ) * valuationEqOne_2 v c) / φ v.valuationIdentity_2 ^ valuationEqOne_2 v c) = 0 := by
    rw [w.valuationIdentityIdentity_2 (zpow_ne_zero _ hw0) (zpow_ne_zero _ hu0), PlaceImpl.valuationIdentityIdentity, PlaceImpl.valuationIdentityIdentity, PlaceImpl.valuationIdentityEqOne, h.2,
      PlaceImpl.valuationIdentityEqOne]
    ring
  have hvalImpl : w.val (w.valuationIdentity_2 ^ ((e : ℤ) * valuationEqOne_2 v c) / φ v.valuationIdentity_2 ^ valuationEqOne_2 v c) = 1 := by
    rw [w.aevalEqC hunImpl, hordImpl]
    rfl
  have hValuationIdentityIdentity_30 : w.val (w.valuationIdentity_2 ^ ((e : ℤ) * valuationEqOne_2 v c) / φ v.valuationIdentity_2 ^ valuationEqOne_2 v c)⁻¹ = 1 := by
    rw [map_inv₀, hvalImpl, inv_one]
  refine ⟨polynomialIdentity w (w.valuationIdentity_2 ^ ((e : ℤ) * valuationEqOne_2 v c) / φ v.valuationIdentity_2 ^ valuationEqOne_2 v c), ?_, ?_⟩
  · intro h0
    have h1 := polynomialIdentityIdentity_52 w hvalImpl.le hValuationIdentityIdentity_30.le
    rw [mul_inv_cancel₀ hunImpl, polynomialIdentityEqOne_9, h0, zero_mul] at h1
    exact one_ne_zero h1
  · rw [imagePolynomialIdentity, imagePolynomialIdentity, imageEqMul_2 φ h c, Finset.image_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    simp only [Function.comp_apply]
    have hgeImpl : v.WithTopCondition (x * v.valuationIdentity_2 ^ valuationEqOne_2 v c) 0 := by
      have h1 : v.WithTopCondition x (-valuationEqOne_2 v c) := submoduleSpanInduction_9 v (Submodule.subset_span (Finset.mem_coe.2 hx))
      have h2 : v.WithTopCondition (v.valuationIdentity_2 ^ valuationEqOne_2 v c) (valuationEqOne_2 v c) :=
        (v.valuationIff_3 (zpow_ne_zero _ v.valuationIdentityNeZero_2)).2 (by rw [PlaceImpl.valuationIdentityIdentity, PlaceImpl.valuationIdentityEqOne, mul_one])
      simpa using h1.mul h2
    have hxv : w.val (φ (x * v.valuationIdentity_2 ^ valuationEqOne_2 v c)) ≤ 1 := by
      rw [powIdentity_1067 φ h]
      exact pow_le_one' (v.valuationIff_10.1 hgeImpl) e
    rw [hψ, mul_comm (polynomialIdentity w _), ← polynomialIdentityIdentity_52 w hxv hvalImpl.le]
    congr 1
    rw [map_mul, map_zpow₀]
    field_simp

theorem matrixEqRange_3 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < finrankLeMinpoly φ) (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (v : PlaceImpl κ Φ)
    (s : Finset (PlaceImpl κ L)) (e : PlaceImpl κ L → ℕ) (hs : ∀ w e', AlgebraMapIntermediateFieldCondition φ w v e' ↔ w ∈ s ∧ e' = e w) :
    ∑ w ∈ s, e w * wt (l.map (Finset.image φ)) w = finrankLeMinpoly φ * wt l v := by
  have hCharZeroEqCharZeroOfInjective : CharZero L := charZero_of_injective_algebraMap (algebraMap κ L).injective
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have : Algebra.IsSeparable φ.fieldRange L := inferInstance
  obtain ⟨s', e', f, hs', hf, hfacInProof, hsum⟩ := sumIdentity_102 φ hφ v
  have hss : s' = s := by
    ext w
    constructor
    · intro hw
      exact ((hs w _).1 ((hs' w (e' w)).2 ⟨hw, rfl⟩)).1
    · intro hw
      exact ((hs' w (e w)).1 ((hs w (e w)).2 ⟨hw, rfl⟩)).1
  have hee : ∀ w ∈ s, e' w = e w := fun w hw => (((hs' w (e w)).1 ((hs w (e w)).2 ⟨hw, rfl⟩)).2).symm
  have key : ∀ w ∈ s, wt (l.map (Finset.image φ)) w = f w * wt l v := by
    intro w hw
    have hw' : w ∈ s' := hss ▸ hw
    have hL : AlgebraMapIntermediateFieldCondition φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
    obtain ⟨ψ, hψ⟩ := polynomialIdentityIdentity_15 φ hL
    have hrk : finrankLeMinpoly ψ = f w := hf w hw' ψ hψ
    have hpos : 0 < finrankLeMinpoly ψ := hrk ▸ hfacInProof w hw'
    have h1 : wt (l.map (Finset.image φ)) w = trdegSSup κ ((l.map (imagePolynomialIdentity v)).map (Finset.image ψ)) := by
      unfold wt
      symm
      apply trdegSSupIdentity_2
      rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun c _ => ?_
      obtain ⟨g, hg, hc⟩ := gNeImage φ hL ψ hψ c
      exact ⟨g, hg, by simpa [Function.comp] using hc⟩
    rw [h1, ← hrk]
    by_cases hE : Algebra.EssFiniteType κ (MeasureSubgroupEquivCondition v)
    · exact imageEqMul_3 ψ hpos
    · have h2 : trdegSSup κ (l.map (imagePolynomialIdentity v)) = 0 := by
        by_contra h
        exact hE (essFiniteTypeInProof_4 (AlgHom.id κ _) _ h)
      have h3 : trdegSSup κ ((l.map (imagePolynomialIdentity v)).map (Finset.image ψ)) = 0 := by
        by_contra h
        exact hE (essFiniteTypeInProof_4 ψ _ h)
      rw [h3]
      simp [wt, h2]
  rw [Finset.sum_congr rfl fun w hw => by rw [key w hw], ← hss]
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hee w (hss ▸ hw)]
  ring
theorem prodMemSum_24 (K₁ L ι : Type) [Field K₁] [Field L] [Algebra K₁ L]
    (M : Submodule K₁ L) (s : Finset ι) (x : ι → L) (k : ι → ℕ) (hx : ∀ i ∈ s, x i ∈ M) :
    ∏ i ∈ s, x i ^ k i ∈ M ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M (hx i (Finset.mem_insert_self i s)) _)
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem cardLeFinrank_22 {L : Type} [Field L] [Algebra κ L] (K₁ K : IntermediateField κ L)
    (hK : K₁ ≤ K) (u : Fin t → L) (hu : AlgebraicIndependent K₁ u) (hKMembership_3 : ∀ i, u i ∈ K) (w : L) (hw : w ≠ 0)
    (B : Finset L) (hB : ∀ c : L → L, (∀ b ∈ B, c b ∈ K) → ∑ b ∈ B, c b * b = 0 → ∀ b ∈ B, c b = 0)
    (M N P : Submodule K₁ L) [FiniteDimensional K₁ P] (hWMemM : w ∈ M) (huM : ∀ i, u i * w ∈ M)
    (hN : ∀ b ∈ B, b ∈ N) (q : ℕ) (hP : M ^ q * N ≤ P) :
    B.card * (q + t).choose t ≤ Module.finrank K₁ P := by
  classical
  set E : Finset (Option (Fin t) →₀ ℕ) := (Finset.univ : Finset (Option (Fin t))).finsuppAntidiag q with hE
  have submoduleSpanInProof_53 : ∀ e ∈ E, e none + ∑ i, e (some i) = q := by
    intro e he
    rw [hE, Finset.mem_finsuppAntidiag] at he
    rw [← he.1, Fintype.sum_option]
  let d : (Option (Fin t) →₀ ℕ) → (Fin t →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun i => e (some i))
  have hd : ∀ e ∈ E, ∀ e' ∈ E, d e = d e' → e = e' := by
    intro e he e' heImpl h
    have h1 : ∀ i, e (some i) = e' (some i) := fun i => by
      have := congrArg (fun f => f i) h
      simpa [d] using this
    have hs := submoduleSpanInProof_53 e he
    have hs' := submoduleSpanInProof_53 e' heImpl
    have h2 : ∑ i, e (some i) = ∑ i, e' (some i) := Finset.sum_congr rfl fun i _ => h1 i
    ext o
    cases o with
    | none => omega
    | some i => exact h1 i
  let U : (Option (Fin t) →₀ ℕ) → L := fun e => aeval u (monomial (d e) (1 : K₁))
  have hUe : ∀ e, U e = ∏ i, u i ^ e (some i) := by
    intro e
    simp [U, d, aeval_monomial, Finsupp.prod_fintype]
  have hUK : ∀ e, U e ∈ K := by
    intro e
    rw [hUe]
    exact prod_mem fun i _ => pow_mem (hKMembership_3 i) _
  have hU : LinearIndependent K₁ (fun e : ↥E => U e) := by
    have h0 : LinearIndependent K₁ (fun m : Fin t →₀ ℕ => aeval u (monomial m (1 : K₁))) := by
      have := (MvPolynomial.basisMonomials (Fin t) K₁).linearIndependent.map' (aeval u).toLinearMap
        (LinearMap.ker_eq_bot.mpr hu)
      rw [MvPolynomial.coe_basisMonomials] at this
      exact this
    exact h0.comp (fun e : ↥E => d e) (fun e e' h => Subtype.ext (hd e e.2 e' e'.2 h))
  let F : ↥E × ↥B → L := fun p => w ^ q * U p.1 * p.2
  have hF : ∀ p, F p ∈ P := by
    rintro ⟨e, b⟩
    apply hP
    have hq := submoduleSpanInProof_53 e e.2
    have heq : w ^ q * U e = w ^ (e.1 none) * ∏ i, (u i * w) ^ (e.1 (some i)) := by
      rw [hUe, ← hq, pow_add]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    have hm : w ^ q * U e ∈ M ^ q := by
      rw [heq, ← hq, pow_add]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M hWMemM _)
        (prodMemSum_24 K₁ L (Fin t) M Finset.univ (fun i => u i * w) (fun i => e.1 (some i))
          fun i _ => huM i)
    exact Submodule.mul_mem_mul hm (hN b b.2)
  have hFi : LinearIndependent K₁ F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have key : ∀ b : ↥B, ∑ e : ↥E, g (e, b) • U e = 0 := by
      let c : L → L := fun y => if h : y ∈ B then ∑ e : ↥E, (g (e, ⟨y, h⟩) : L) * U e else 0
      have hc : ∀ b ∈ B, c b ∈ K := by
        intro b hb
        simp only [c, hb, ↓reduceDIte]
        exact sum_mem fun e _ => mul_mem (hK (g _).2) (hUK e)
      have hsum : ∑ b ∈ B, c b * b = 0 := by
        have : ∑ p, g p • F p = w ^ q * ∑ b ∈ B, c b * b := by
          rw [Fintype.sum_prod_type_right, ← Finset.sum_coe_sort B, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [c, b.2, ↓reduceDIte, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [F, Algebra.smul_def, IntermediateField.algebraMap_apply]
          ring
        rw [this] at hg
        exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hw)
      intro b
      have := hB c hc hsum b b.2
      simp only [c, b.2, ↓reduceDIte] at this
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using this
    exact Fintype.linearIndependent_iff.mp hU (fun e => g (e, p.2)) (key p.2) p.1
  let F' : ↥E × ↥B → P := fun p => ⟨F p, hF p⟩
  have hF' : LinearIndependent K₁ F' := LinearIndependent.of_comp P.subtype (by exact hFi)
  have hcard := hF'.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  have hCardEqAdd_3 : E.card = (q + t).choose t := by
    rw [hE, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      show t + 1 + q - 1 = q + t by omega, Nat.choose_symm_add]
  rw [hCardEqAdd_3] at hcard
  rw [mul_comm]
  exact hcard

theorem finrankBound_107 {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K₁ : IntermediateField κ L) (s : Finset Φ) :
    Module.finrank K₁ (Submodule.span K₁ (j '' (s : Set Φ))) ≤ Module.finrank κ (Submodule.span κ (s : Set Φ)) := by
  set V := Submodule.span κ (s : Set Φ) with hVdef
  let bs := Module.finBasis κ V
  let f : Fin (Module.finrank κ V) → L := fun i => j (bs i : Φ)
  have hsub : j '' (s : Set Φ) ⊆ Submodule.span K₁ (Set.range f) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∈ V := Submodule.subset_span hx
    have h1 := bs.sum_repr ⟨x, hxV⟩
    have hx' : x = ∑ i, (bs.repr ⟨x, hxV⟩ i) • (bs i : Φ) := by
      have h2 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h2
      simpa using h2.symm
    rw [hx', map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional K₁ (Submodule.span K₁ (Set.range f)) :=
    FiniteDimensional.span_of_finite K₁ (Set.finite_range f)
  calc Module.finrank K₁ (Submodule.span K₁ (j '' (s : Set Φ)))
      ≤ Module.finrank K₁ (Submodule.span K₁ (Set.range f)) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    _ ≤ Fintype.card (Fin (Module.finrank κ V)) := finrank_range_le_card f
    _ = Module.finrank κ V := Fintype.card_fin _

theorem submoduleBound_90 {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K₁ : IntermediateField κ L) (a : Finset Φ) (q m : ℕ) :
    Submodule.span K₁ (j '' (a : Set Φ)) ^ q * Submodule.span K₁ (j '' ((a ^ m : Finset Φ) : Set Φ)) ≤
      Submodule.span K₁ (j '' ((a ^ (q + m) : Finset Φ) : Set Φ)) := by
  have himgImpl : ∀ n : ℕ, j '' ((a ^ n : Finset Φ) : Set Φ) = (j '' (a : Set Φ)) ^ n := by
    intro n
    rw [Finset.coe_pow]
    exact Set.image_pow j _ n
  rw [himgImpl m, himgImpl (q + m), Submodule.span_pow, Submodule.span_mul_span, pow_add]

theorem valueEqZero_1049 {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K : IntermediateField κ L) [FiniteDimensional K L] (a : Finset Φ) (x₀ : Φ) (hx₀ : x₀ ∈ a) (hValueNeZero_42 : x₀ ≠ 0)
    (h : adjoin κ (placeWithZero a) = ⊤) (hgen : IntermediateField.adjoin K (Set.range j) = ⊤) :
    ∃ (m : ℕ) (B : Finset L), B.card = Module.finrank K L ∧ (∀ b ∈ B, b ∈ j '' ((a ^ m : Finset Φ) : Set Φ)) ∧
      ∀ c : L → L, (∀ b ∈ B, c b ∈ K) → ∑ b ∈ B, c b * b = 0 → ∀ b ∈ B, c b = 0 := by
  classical
  set w := j x₀ with hw
  have hw0 : w ≠ 0 := (map_ne_zero j).mpr hValueNeZero_42
  let T : Submonoid L :=
    { carrier := {y | ∃ n, ∃ m ∈ a ^ n, y = j m / w ^ n}
      mul_mem' := by
        rintro _ _ ⟨n, m, hm, rfl⟩ ⟨n', m', hm', rfl⟩
        refine ⟨n + n', m * m', ?_, ?_⟩
        · rw [pow_add]; exact Finset.mul_mem_mul hm hm'
        · rw [map_mul, pow_add, mul_div_mul_comm]
      one_mem' := ⟨0, 1, by simp, by simp⟩ }
  set S : Set L := (fun x => j x / w) '' (a : Set Φ) with hS
  have hST : S ⊆ (T : Set L) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1, x, by simpa using hx, by simp⟩
  have hle : adjoin κ (placeWithZero a) ≤ ((IntermediateField.adjoin K S).restrictScalars κ).comap j := by
    rw [adjoin_le_iff]
    rintro c ⟨x, x', rfl⟩
    change j ((x : Φ) / x') ∈ IntermediateField.adjoin K S
    have e : j ((x : Φ) / x') = (j x / w) / (j x' / w) := by
      rw [map_div₀, div_div_div_cancel_right₀ hw0]
    rw [e]
    exact div_mem (subset_adjoin _ _ ⟨x, x.2, rfl⟩) (subset_adjoin _ _ ⟨x', x'.2, rfl⟩)
  have hsub : Set.range j ⊆ IntermediateField.adjoin K S := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin κ (placeWithZero a) := by rw [h]; trivial
    exact hle hy
  have hallImpl : IntermediateField.adjoin K S = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin_le_iff.mpr hsub
  have hA : Algebra.adjoin K S = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hallImpl, IntermediateField.top_toSubalgebra]
  have hspanImpl : Submodule.span K (T : Set L) = ⊤ := by
    rw [eq_top_iff]
    have h1 := Algebra.adjoin_eq_span (R := K) (s := S)
    rw [hA, Algebra.top_toSubmodule] at h1
    rw [h1]
    exact Submodule.span_mono (Submonoid.closure_le.mpr hST)
  obtain ⟨b, hbT, hbspanImpl, hElimIdentity_4⟩ := exists_linearIndependent K (T : Set L)
  have hbfin : b.Finite := hElimIdentity_4.setFinite
  set F := hbfin.toFinset with hF
  have hbtop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → L)) := by
    rw [Subtype.range_coe, hbspanImpl, hspanImpl]
  let bbImpl := Module.Basis.mk hElimIdentity_4 hbtop
  have hcard : Module.finrank K L = F.card := by
    rw [Module.finrank_eq_nat_card_basis bbImpl, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card b hbfin]
  have hT : ∀ y ∈ b, ∃ n, ∃ m ∈ a ^ n, y = j m / w ^ n := fun y hy => hbT hy
  choose! N aInProof_2 monicInProof_38 hy using hT
  set m := F.sup N with hm
  have hinj : Function.Injective (fun y : L => y * w ^ m) := mul_left_injective₀ (pow_ne_zero m hw0)
  refine ⟨m, F.image (fun y => y * w ^ m), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hcard]
  · intro b' hb'
    obtain ⟨y, nonnegativeGt, rfl⟩ := Finset.mem_image.mp hb'
    have hyb : y ∈ b := hbfin.mem_toFinset.mp nonnegativeGt
    have hle : N y ≤ m := Finset.le_sup nonnegativeGt
    refine ⟨aInProof_2 y * x₀ ^ (m - N y), ?_, ?_⟩
    · have : a ^ m = a ^ N y * a ^ (m - N y) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [Finset.mem_coe, this]
      exact Finset.mul_mem_mul (monicInProof_38 y hyb) (Finset.pow_mem_pow hx₀)
    · have e := hy y hyb
      calc j (aInProof_2 y * x₀ ^ (m - N y)) = j (aInProof_2 y) * w ^ (m - N y) := by rw [map_mul, map_pow]
        _ = j (aInProof_2 y) / w ^ N y * (w ^ N y * w ^ (m - N y)) := by field_simp
        _ = y * w ^ m := by rw [← e, ← pow_add, Nat.add_sub_cancel' hle]
  · intro c hc hsum b' hb'
    obtain ⟨y, nonnegativeGt, rfl⟩ := Finset.mem_image.mp hb'
    rw [Finset.sum_image (fun y1Impl _ y2 _ e => hinj e)] at hsum
    have hsum' : ∑ z ∈ F, c (z * w ^ m) * z = 0 := by
      have : (∑ z ∈ F, c (z * w ^ m) * z) * w ^ m = 0 := by
        rw [Finset.sum_mul, ← hsum]
        exact Finset.sum_congr rfl fun z _ => by ring
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero m hw0)
    have hcKImpl : ∀ z ∈ F, c (z * w ^ m) ∈ K := fun z hz => hc _ (Finset.mem_image_of_mem _ hz)
    have : Fintype b := hbfin.fintype
    have hli := linearIndependent_iff'.mp hElimIdentity_4 Finset.univ
      (fun z => if hz : (z : L) ∈ F then (⟨c (z * w ^ m), hcKImpl z hz⟩ : K) else 0)
    have h0 := hli (by
      rw [← hsum']
      rw [Finset.sum_subtype F (p := fun z => z ∈ b) (fun z => hbfin.mem_toFinset)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : (z : L) ∈ F := hbfin.mem_toFinset.mpr z.2
      rw [dif_pos hz]; rfl)
      ⟨y, hbfin.mem_toFinset.mp nonnegativeGt⟩ (Finset.mem_univ _)
    rw [dif_pos nonnegativeGt] at h0
    exact congrArg Subtype.val h0

theorem replicateLeFinrank (ha : PlaceWithZeroCondition a) (ht : Algebra.trdeg κ Φ = t) (h : adjoin κ (placeWithZero a) = ⊤) : ∃ q₀, ∀ q,
    trdegSSup κ (List.replicate t a) * (q + t).choose t ≤
      Module.finrank κ (Submodule.span κ ((a ^ (q + q₀) : Finset Φ) : Set Φ)) := by
  obtain ⟨x₀, hx₀, hValueNeZero_42⟩ := ha
  have hlen : (List.replicate t a).length = t := List.length_replicate
  let π : Fin t × a → Fin (List.replicate t a).length := fun p => Fin.cast hlen.symm p.1
  let x : Fin t × a → Φ := fun p => (p.2 : Φ)
  have hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 := fun i => ⟨(Fin.cast hlen i, ⟨x₀, hx₀⟩), by simp [π], hValueNeZero_42⟩
  obtain ⟨L, _, _, j, lam, aevalElim_16⟩ := existsLamToRingHom (κ := κ) π x hx
  have hReplicateEqBy : GroundBasisCondition (List.replicate t a) π x := by
    intro i
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, π, x, List.get_eq_getElem, List.getElem_replicate]
    constructor
    · rintro ⟨p, -, rfl⟩
      exact p.2.2
    · intro hy
      exact ⟨(Fin.cast hlen i, ⟨y, hy⟩), by simp, rfl⟩
  have hByIdentity_240 : ∀ c ∈ List.replicate t a, PlaceWithZeroCondition c := by
    intro c hc
    rw [List.eq_of_mem_replicate hc]
    exact ⟨x₀, hx₀, hValueNeZero_42⟩
  have hI := trdegSSupEqFinrank (κ := κ) hByIdentity_240 (by rw [ht, hlen]) hReplicateEqBy aevalElim_16
  by_cases hI0 : trdegSSup κ (List.replicate t a) = 0
  · exact ⟨0, fun q => by simp [hI0]⟩
  set K := adjoin κ (Set.range lam) with hLogIdentity_4
  have hfin : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hind : AlgebraicIndependent κ lam := by
    rw [aevalElim_16.essFiniteTypeEqTrdeg.2.2, trdeg_eq_zero_iff.2 inferInstance, zero_add, ht, Fintype.card_fin, hlen]
  let S : Set (Fin t × a) := {p | (p.2 : Φ) ≠ x₀}
  let K₁ := adjoin κ (lam '' S)
  let u : Fin t → L := fun i => lam (i, ⟨x₀, hx₀⟩)
  have hu : AlgebraicIndependent K₁ u := by
    have h1 := ((AlgebraicIndependent.iff_adjoin_image (x := lam) S).1 hind).2
    have h2 : AlgebraicIndependent (Algebra.adjoin κ (lam '' S)) u :=
      h1.comp (fun i => ⟨(i, ⟨x₀, hx₀⟩), by simp [S]⟩) (by
        intro i i' hii'
        simpa using congrArg (fun p : (Sᶜ : Set (Fin t × a)) => (p : Fin t × a).1) hii')
    exact IntermediateField.algebraicIndependent_adjoin_iff.2 h2
  have hK : K₁ ≤ K := adjoin.mono _ _ _ (Set.image_subset_range _ _)
  have hKMembership_3 : ∀ i, u i ∈ K := fun i => subset_adjoin _ _ ⟨_, rfl⟩
  have hw : j x₀ ≠ 0 := (map_ne_zero j).2 hValueNeZero_42
  have hgen : IntermediateField.adjoin K (Set.range j) = ⊤ := by
    have hle : Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) ≤
        (IntermediateField.adjoin K (Set.range j)).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
      · exact subset_adjoin _ _ ⟨y, rfl⟩
      · have hs : lam s ∈ K := subset_adjoin _ _ ⟨s, rfl⟩
        exact (IntermediateField.adjoin K (Set.range j)).algebraMap_mem ⟨lam s, hs⟩
    rw [aevalElim_16.gen] at hle
    exact eq_top_iff.2 fun y _ => hle (Subfield.mem_top y)
  obtain ⟨m, B, hBcard, hBmem, hAlgebraicIndependentMatroidIsBasis⟩ := valueEqZero_1049 j K a x₀ hx₀ hValueNeZero_42 h hgen
  refine ⟨m, fun q => ?_⟩
  let M := Submodule.span K₁ (j '' (a : Set Φ))
  let N := Submodule.span K₁ (j '' ((a ^ m : Finset Φ) : Set Φ))
  let P := Submodule.span K₁ (j '' ((a ^ (q + m) : Finset Φ) : Set Φ))
  have : FiniteDimensional K₁ P :=
    FiniteDimensional.span_of_finite K₁ ((Finset.finite_toSet _).image _)
  have hWMemM : j x₀ ∈ M := Submodule.subset_span ⟨x₀, hx₀, rfl⟩
  have huM : ∀ i, u i * j x₀ ∈ M := by
    intro i
    have hr := aevalElim_16.rel (Fin.cast hlen.symm i)
    rw [← Finset.add_sum_erase _ _ (a := ((i, ⟨x₀, hx₀⟩) : Fin t × a)) (by simp [π])] at hr
    have he := eq_neg_of_add_eq_zero_left hr
    simp only [x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
    change lam (i, ⟨x₀, hx₀⟩) * j x₀ ∈ M
    rw [he]
    refine M.neg_mem (M.sum_mem fun s hs => ?_)
    have hs1 : s.1 = i := by
      have h' := Finset.mem_of_mem_erase hs
      simp [π, Fin.ext_iff] at h'
      exact Fin.ext h'
    have hs2Impl : s ∈ S := by
      intro hsx
      apply Finset.ne_of_mem_erase hs
      exact Prod.ext hs1 (Subtype.ext hsx)
    have hl : lam s ∈ K₁ := subset_adjoin _ _ ⟨s, hs2Impl, rfl⟩
    have : lam s * j (s.2 : Φ) = (⟨lam s, hl⟩ : K₁) • j (s.2 : Φ) := rfl
    rw [this]
    exact M.smul_mem _ (Submodule.subset_span ⟨s.2, s.2.2, rfl⟩)
  have hN : ∀ b ∈ B, b ∈ N := fun b hb => Submodule.subset_span (hBmem b hb)
  have hP : M ^ q * N ≤ P := submoduleBound_90 j K₁ a q m
  have h1 := cardLeFinrank_22 K₁ K hK u hu hKMembership_3 (j x₀) hw B hAlgebraicIndependentMatroidIsBasis M N P hWMemM huM hN q hP
  have h2 := finrankBound_107 j K₁ (a ^ (q + m))
  rw [hI, ← hBcard]
  exact h1.trans h2
theorem finrankIdentity_75 (t : ℕ) : ∀ (κ' Φ' : Type) [Field κ'] [Field Φ'] [Algebra κ' Φ'] [CharZero κ']
    [Algebra.EssFiniteType κ' Φ'] (a' : Finset Φ'), PlaceWithZeroCondition a' → Algebra.trdeg κ' Φ' = t → algebraicIndependentEqZero κ' (placeWithZero a') = t →
    Module.finrank κ' (Submodule.span κ' (a' : Set Φ')) ≤ (t + 1) * trdegSSup κ' (List.replicate t a') := by
  induction t with
  | zero =>
    intro κ' Φ' _ _ _ _ _ a' ha ht h
    have hp := replicatePos ha ht h
    simp only [List.replicate_zero, finrankIdentity_110] at hp ⊢
    have : Module.Finite κ' Φ' := Module.finite_of_finrank_pos hp
    simpa using Submodule.finrank_le (Submodule.span κ' (a' : Set Φ'))
  | succ t ih =>
    intro κ' Φ' _ _ _ _ _ a' ha ht h
    obtain ⟨y, hy, hy0⟩ := ha
    let x : a' → Φ' := fun s => (s : Φ')
    let π : a' → Fin 1 := fun _ => 0
    have hx' : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 := fun i => ⟨⟨y, hy⟩, Subsingleton.elim _ _, hy0⟩
    obtain ⟨L, _, _, j, lam, hs⟩ := existsLamToRingHom (κ := κ') π x hx'
    have logHeightLeNum : algebraicIndependentEqZero κ' (totalDegreeEqAeval x) ≠ 0 := by
      change algebraicIndependentEqZero κ' (placeWithZero a') ≠ 0
      rw [h]
      exact_mod_cast Nat.succ_ne_zero t
    have hi : AlgebraicIndependent κ' lam := SubMatrixRelEqCases.pEqZero hs logHeightLeNum
    obtain ⟨evalIdentity_27, -, hiff⟩ := SubMatrixRelEqCases.essFiniteTypeEqTrdeg hs
    have := evalIdentity_27
    have : CharZero (adjoin κ' (Set.range lam)) :=
      charZero_of_injective_algebraMap (algebraMap κ' (adjoin κ' (Set.range lam))).injective
    have htKImpl : Algebra.trdeg (adjoin κ' (Set.range lam)) L = t := by
      have h1 := hiff.mp hi
      rw [ht] at h1
      simp only [Fintype.card_unique, Nat.cast_one, Nat.cast_add] at h1
      exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).mp h1
    have hNormLeK : algebraicIndependentEqZero (adjoin κ' (Set.range lam)) (placeWithZero (a'.image j)) = t := by
      rw [SubMatrixRelEqCases.adjoinEqTrdeg_4 hs hx' (by rw [h, ht])]
      exact htKImpl
    have haK : PlaceWithZeroCondition (a'.image j) := ⟨j y, Finset.mem_image_of_mem _ hy, by simpa using hy0⟩
    have hAdjoinIdentity_10 := ih (adjoin κ' (Set.range lam)) L (a'.image j) haK htKImpl hNormLeK
    have addBoundCls : PlaceWithZeroCondition a' := ⟨y, hy, hy0⟩
    have hI : trdegSSup κ' (List.replicate (t + 1) a') =
        trdegSSup (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by
      have hOneLeLog : GroundBasisCondition [a'] π x := by
        intro i
        ext z
        have hi0Impl : ∀ s : a', (0 : Fin 1) = i := fun _ => Fin.ext (by have := i.2; simp at this ⊢)
        simp [x, π]
        exact fun hz => hi0Impl ⟨z, hz⟩
      rw [List.replicate_succ', trdegSSupIdentity (l := [a']) (π := π) (by simpa using addBoundCls)
        (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact addBoundCls) hOneLeLog (by simpa using ht) hs]
      simp [List.map_replicate]
    have hpos := replicatePos addBoundCls ht h
    obtain ⟨hfd, hclImpl⟩ := finiteDimensionalLeTrdegSSup (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact addBoundCls) hpos.ne'
    have := hfd
    have hfin := SubMatrixRelEqCases.finrankBound_9 hs hi ⟨⟨y, hy⟩, hy0⟩
    have hr1 : Set.range x = (a' : Set Φ') := by
      ext z
      simp [x]
    have hr2Impl : Set.range (j ∘ x) = ((a'.image j : Finset L) : Set L) := by
      ext z
      simp [x]
    rw [hr1, hr2Impl] at hfin
    rw [hI] at hclImpl ⊢
    calc Module.finrank κ' (Submodule.span κ' (a' : Set Φ'))
        ≤ (t + 1) * trdegSSup (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) +
          trdegSSup (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by omega
      _ = (t + 1 + 1) * trdegSSup (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by ring
theorem finrankLeReplicate (ha : PlaceWithZeroCondition a) (ht : Algebra.trdeg κ Φ = t) (h : algebraicIndependentEqZero κ (placeWithZero a) = t) :
    Module.finrank κ (Submodule.span κ (a : Set Φ)) ≤ (t + 1) * trdegSSup κ (List.replicate t a) :=
  finrankIdentity_75 t κ Φ a ha ht h
theorem powBoundInProof_1231 (Q r n : ℕ) : (Q + r) ^ (n + 1) ≤ Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Q + r) ^ n * Q ≤ (Q + r) ^ (n + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc (Q + r) ^ (n + 1 + 1) = (Q + r) ^ (n + 1) * Q + r * (Q + r) ^ (n + 1) := by ring
      _ ≤ (Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n) * Q + r * (Q + r) ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = Q ^ (n + 1 + 1) + (n + 1) * r * ((Q + r) ^ n * Q) + r * (Q + r) ^ (n + 1) := by ring
      _ ≤ Q ^ (n + 1 + 1) + (n + 1) * r * (Q + r) ^ (n + 1) + r * (Q + r) ^ (n + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) _
      _ = Q ^ (n + 1 + 1) + (n + 1 + 1) * r * (Q + r) ^ (n + 1) := by ring

theorem powBoundInProof_1697 (Q r n t : ℕ) (h : (n + 1) * r * (t + 2) ≤ Q + r) :
    (t + 1) * (Q + r) ^ (n + 1) ≤ (t + 2) * Q ^ (n + 1) := by
  have h1 := powBoundInProof_1231 Q r n
  have h2 : (t + 2) * ((n + 1) * r * (Q + r) ^ n) ≤ (Q + r) ^ (n + 1) := by
    calc (t + 2) * ((n + 1) * r * (Q + r) ^ n) = ((n + 1) * r * (t + 2)) * (Q + r) ^ n := by ring
      _ ≤ (Q + r) * (Q + r) ^ n := Nat.mul_le_mul_right _ h
      _ = (Q + r) ^ (n + 1) := by ring
  have h3 : (t + 2) * (Q + r) ^ (n + 1) ≤ (t + 2) * Q ^ (n + 1) + (Q + r) ^ (n + 1) := by
    calc (t + 2) * (Q + r) ^ (n + 1) ≤ (t + 2) * (Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n) :=
          Nat.mul_le_mul_left _ h1
      _ = (t + 2) * Q ^ (n + 1) + (t + 2) * ((n + 1) * r * (Q + r) ^ n) := by ring
      _ ≤ (t + 2) * Q ^ (n + 1) + (Q + r) ^ (n + 1) := Nat.add_le_add_left h2 _
  have : (t + 2) * (Q + r) ^ (n + 1) = (t + 1) * (Q + r) ^ (n + 1) + (Q + r) ^ (n + 1) := by ring
  omega

theorem powLeFactorial_10 (q k : ℕ) : (q + 1) ^ k ≤ k.factorial * (q + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]; exact Nat.pow_succ_le_ascFactorial _ _

theorem powPos_22 (t q₀ c N M : ℕ) (h : (t + 2).factorial * c * N < M) :
    ∃ q, 0 < q + q₀ ∧ c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N)) < M * (q + (t + 1)).choose (t + 1) := by
  refine ⟨(t + 1) * (q₀ + 1) * (t + 2), ?_, ?_⟩
  · have : 0 < (t + 1) * (q₀ + 1) * (t + 2) := by positivity
    omega
  set q := (t + 1) * (q₀ + 1) * (t + 2) with hq
  have hr : (t + 1) * q₀ * (t + 2) ≤ (q + 1) + q₀ := by
    have : (t + 1) * q₀ * (t + 2) ≤ q := by
      rw [hq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    omega
  have h1 := powBoundInProof_1697 (q + 1) q₀ t t hr
  have h2 : (q + q₀) ^ (t + 1) ≤ (q + 1 + q₀) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 := powLeFactorial_10 q (t + 1)
  set D := (t + 2).factorial * c * N with hD
  set C := (q + (t + 1)).choose (t + 1)
  set F := (t + 1).factorial
  have hF : (t + 2).factorial = (t + 2) * F := Nat.factorial_succ _
  have hpos : 0 < (t + 2) * (q + 1) ^ (t + 1) := by positivity
  have e1 : (t + 2) * F * (c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N))) = D * ((t + 1) * (q + q₀) ^ (t + 1)) := by
    rw [hD, hF]; ring
  have s1 : D * ((t + 1) * (q + q₀) ^ (t + 1)) ≤ D * ((t + 2) * (q + 1) ^ (t + 1)) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h2) h1)
  have s2 : D * ((t + 2) * (q + 1) ^ (t + 1)) < M * ((t + 2) * (q + 1) ^ (t + 1)) :=
    Nat.mul_lt_mul_of_pos_right h hpos
  have s3Impl : M * ((t + 2) * (q + 1) ^ (t + 1)) ≤ (t + 2) * F * (M * C) := by
    calc M * ((t + 2) * (q + 1) ^ (t + 1)) ≤ M * ((t + 2) * (F * C)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = (t + 2) * F * (M * C) := by ring
  have hF0 : 0 < (t + 2) * F := by positivity
  have key : (t + 2) * F * (c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N))) < (t + 2) * F * (M * C) := by
    rw [e1]; exact lt_of_le_of_lt s1 (lt_of_lt_of_le s2 s3Impl)
  exact Nat.lt_of_mul_lt_mul_left key

theorem powMemPowPowNeZero (a : Finset Φ) (ha : PlaceWithZeroCondition a) (n : ℕ) : PlaceWithZeroCondition (a ^ n) := by
  obtain ⟨x, hx, hx0⟩ := ha
  exact ⟨x ^ n, Finset.pow_mem_pow hx, pow_ne_zero _ hx0⟩

theorem powEqMul_56 (l : List (Finset Φ)) (a : Finset Φ) (hl : ∀ c ∈ l, PlaceWithZeroCondition c) (ha : PlaceWithZeroCondition a) (q : ℕ) :
    trdegSSup κ (a ^ q :: l) = q * trdegSSup κ (a :: l) := by
  induction q with
  | zero => rw [pow_zero, Nat.zero_mul]; exact valueEqZero_1166 (κ := κ) (l := l) (1 : Φ)
  | succ q ih =>
    rw [pow_succ, mulEqAdd_187 hl (powMemPowPowNeZero a ha q) ha, ih]; ring

theorem replicateIdentity (a : Finset Φ) (ha : PlaceWithZeroCondition a) (q k : ℕ) (l : List (Finset Φ)) (hl : ∀ c ∈ l, PlaceWithZeroCondition c) :
    trdegSSup κ (List.replicate k (a ^ q) ++ l) = q ^ k * trdegSSup κ (List.replicate k a ++ l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have hl' : ∀ c ∈ a ^ q :: l, PlaceWithZeroCondition c := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact powMemPowPowNeZero a ha q
      · exact hl c hc
    have hWEqBy : ∀ c ∈ List.replicate k a ++ l, PlaceWithZeroCondition c := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact ha
      · exact hl c hc
    have p1 : (List.replicate (k + 1) (a ^ q) ++ l).Perm (List.replicate k (a ^ q) ++ (a ^ q :: l)) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have p2 : (List.replicate k a ++ (a ^ q :: l)).Perm (a ^ q :: (List.replicate k a ++ l)) :=
      List.perm_middle
    have p3Impl : (List.replicate (k + 1) a ++ l).Perm (a :: (List.replicate k a ++ l)) := by
      rw [List.replicate_succ]; rfl
    rw [unfoldLengthEqEq p1, ih _ hl', unfoldLengthEqEq p2, powEqMul_56 _ a hWEqBy ha, unfoldLengthEqEq p3Impl]; ring

theorem valuationLeSup (O : ValuationSubring Φ) (hO : Over κ O) (s : Finset Φ) (x : Φ)
    (hx : x ∈ Submodule.span κ (s : Set Φ)) : O.valuation x ≤ s.sup O.valuation := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Finset.le_sup (f := O.valuation) hy
  | zero => simp
  | add y z _ _ hy hz => exact (Valuation.map_add _ _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    rw [Algebra.smul_def, map_mul]
    calc O.valuation (algebraMap κ Φ c) * O.valuation y ≤ 1 * O.valuation y :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO c)) _
      _ ≤ s.sup O.valuation := by rw [one_mul]; exact hy

theorem supBound_4 (O : ValuationSubring Φ) (a : Finset Φ) (n : ℕ) :
    (a ^ n).sup O.valuation ≤ a.sup O.valuation ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine Finset.sup_le fun x hx => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hx
    rw [map_mul]
    exact mul_le_mul' ((Finset.le_sup (f := O.valuation) hy).trans ih) (Finset.le_sup (f := O.valuation) hz)

theorem supportIdentity_52 {σ : Type} (O : ValuationSubring Φ) (ℓ P : MvPolynomial σ Φ) (m : ℕ) :
    ((ℓ ^ m * P).support.sup fun α => O.valuation ((ℓ ^ m * P).coeff α)) =
      (ℓ.support.sup fun α => O.valuation (ℓ.coeff α)) ^ m *
        P.support.sup fun α => O.valuation (P.coeff α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ']
    rw [mul_assoc, supportIdentity_13, ih, mul_assoc]

theorem mvPolynomialIdentity_555 {σ : Type} [Fintype σ] (x : σ → Φ) (s : σ) :
    (∑ s', MvPolynomial.X s' * MvPolynomial.C (x s')).coeff (Finsupp.single s 1) = x s := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
  · rw [mul_comm, MvPolynomial.coeff_C_mul]; simp
  · intro s' _ hs'
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have : Finsupp.single s' 1 ≠ Finsupp.single s 1 := fun h => hs' (Finsupp.single_left_injective one_ne_zero h)
    simp [this]
  · simp

theorem valuationLeSup_2 {σ : Type} [Fintype σ] (O : ValuationSubring Φ) (hO : Over κ O) (x : σ → Φ) (b V : Finset Φ)
    (hb : ∀ y ∈ b, ∃ s, x s = y) (m : ℕ) (P : MvPolynomial σ Φ)
    (hc : ∀ α, ((∑ s, MvPolynomial.X s * MvPolynomial.C (x s)) ^ m * P).coeff α ∈ Submodule.span κ (V : Set Φ))
    (α : σ →₀ ℕ) (hα : P.coeff α ≠ 0) :
    O.valuation (P.coeff α) * b.sup O.valuation ^ m ≤ V.sup O.valuation := by
  set ℓ : MvPolynomial σ Φ := ∑ s, MvPolynomial.X s * MvPolynomial.C (x s)
  have h1 : ((ℓ ^ m * P).support.sup fun α => O.valuation ((ℓ ^ m * P).coeff α)) ≤ V.sup O.valuation :=
    Finset.sup_le fun β _ => valuationLeSup O hO V _ (hc β)
  rw [supportIdentity_52] at h1
  have h2 : b.sup O.valuation ≤ ℓ.support.sup fun α => O.valuation (ℓ.coeff α) := by
    refine Finset.sup_le fun y hy => ?_
    obtain ⟨s, rfl⟩ := hb y hy
    by_cases h0 : x s = 0
    · rw [h0, map_zero]; exact zero_le
    · have hcoImpl : ℓ.coeff (Finsupp.single s 1) = x s := mvPolynomialIdentity_555 x s
      have hmem : Finsupp.single s 1 ∈ ℓ.support := by
        rw [MvPolynomial.mem_support_iff, hcoImpl]; exact h0
      have := Finset.le_sup (f := fun α => O.valuation (ℓ.coeff α)) hmem
      rw [hcoImpl] at this; exact this
  have h3 : O.valuation (P.coeff α) ≤ P.support.sup fun α => O.valuation (P.coeff α) :=
    Finset.le_sup (f := fun α => O.valuation (P.coeff α)) (MvPolynomial.mem_support_iff.2 hα)
  calc O.valuation (P.coeff α) * b.sup O.valuation ^ m
      ≤ (P.support.sup fun α => O.valuation (P.coeff α)) * (ℓ.support.sup fun α => O.valuation (ℓ.coeff α)) ^ m :=
        mul_le_mul' h3 (pow_le_pow_left' h2 m)
    _ = _ := mul_comm _ _
    _ ≤ _ := h1

theorem xEqT (x : Cardinal) (t : ℕ) (h : x + (1 : ℕ) = ((t + 1 : ℕ) : Cardinal)) : x = t := by
  have : x < Cardinal.aleph0 := by
    have h2 : x ≤ x + (1:ℕ) := le_self_add
    rw [h] at h2; exact lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 this
  norm_cast at h ⊢; omega

theorem powEqTrdeg (a : Finset Φ) (h : adjoin κ (placeWithZero a) = ⊤) (n : ℕ) :
    algebraicIndependentEqZero κ (placeWithZero (a ^ (n + 1))) = Algebra.trdeg κ Φ := by
  have hle : placeWithZero a ⊆ (adjoin κ (placeWithZero (a ^ (n + 1))) : Set Φ) := by
    rintro w ⟨⟨y, hy⟩, ⟨z, hz⟩, rfl⟩
    by_cases hz0Impl : z = 0
    · simp [hz0Impl]
    · have h1 : z ^ n * y ∈ a ^ (n + 1) := by
        rw [pow_succ]; exact Finset.mul_mem_mul (Finset.pow_mem_pow hz) hy
      have h2 : z ^ (n + 1) ∈ a ^ (n + 1) := Finset.pow_mem_pow hz
      have e : y / z = (z ^ n * y) / z ^ (n + 1) := by
        field_simp
        ring
      apply IntermediateField.subset_adjoin
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, e⟩
  have htop : adjoin κ (placeWithZero (a ^ (n + 1))) = ⊤ := by
    rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]; exact hle
  rw [algebraicIndependentEqZero, htop]
  exact (IntermediateField.topEquiv).trdeg_eq

theorem valuationSubringDistinct_5 (ha : PlaceWithZeroCondition a) (hb : PlaceWithZeroCondition b) (ht : Algebra.trdeg κ Φ = (t + 1 : ℕ)) (h : adjoin κ (placeWithZero a) = ⊤)
    (hb' : algebraicIndependentEqZero κ (placeWithZero b) = (t + 1 : ℕ)) (c : ℕ)
    (hc : (t + 2).factorial * c * trdegSSup κ (b :: List.replicate t a) < trdegSSup κ (List.replicate (t + 1) a)) :
    ∃ (q : ℕ) (s : Φ), 0 < q ∧ s ≠ 0 ∧ ∀ O : ValuationSubring Φ, Over κ O →
      O.valuation s * b.sup O.valuation ^ (c * q) ≤ a.sup O.valuation ^ q := by
  classical
  obtain ⟨y₀, hy₀, hReplicate⟩ := hb
  have hx1 : ∀ i : Fin 1, ∃ s : b, (fun _ : b => (0 : Fin 1)) s = i ∧ (s : Φ) ≠ 0 :=
    fun i => ⟨⟨y₀, hy₀⟩, Subsingleton.elim _ _, hReplicate⟩
  obtain ⟨L, _, _, j, lam, hS⟩ := existsLamToRingHom (κ := κ) (fun _ : b => (0 : Fin 1)) (fun y : b => (y : Φ)) hx1
  have hx : ∃ s : b, (s : Φ) ≠ 0 := ⟨⟨y₀, hy₀⟩, hReplicate⟩
  have hi : AlgebraicIndependent κ lam := by
    refine SubMatrixRelEqCases.pEqZero hS ?_
    change algebraicIndependentEqZero κ (placeWithZero b) ≠ 0
    rw [hb']; exact_mod_cast Nat.succ_ne_zero t
  obtain ⟨evalIdentity_27, -, hiff⟩ := SubMatrixRelEqCases.essFiniteTypeEqTrdeg hS
  have : Algebra.EssFiniteType (adjoin κ (Set.range lam)) L := evalIdentity_27
  have htKImpl : Algebra.trdeg (adjoin κ (Set.range lam)) L = t := by
    have e := hiff.1 hi
    rw [ht, Fintype.card_fin] at e
    exact xEqT _ t e
  have hReplicateEqBy : GroundBasisCondition [b] (fun _ : b => (0 : Fin 1)) (fun y : b => (y : Φ)) := by
    intro i
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    have hi0Impl : (0 : Fin 1) = i := by
      apply Fin.ext
      have := i.isLt
      simp only [List.length_singleton] at this
      simp only [Fin.val_zero]
      omega
    have hgetImpl : [b].get i = b := by
      have : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
      simp [List.get_eq_getElem, this]
    rw [hgetImpl]
    exact ⟨fun ⟨hy, _⟩ => by exact_mod_cast hy, fun hy => ⟨hy, hi0Impl⟩⟩
  set N := trdegSSup κ (b :: List.replicate t a)
  set M := trdegSSup κ (List.replicate (t + 1) a)
  have upper : ∀ n : ℕ, Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (((a ^ (n + 1)).image j : Finset L) : Set L)) ≤
        (t + 1) * ((n + 1) ^ t * N) := by
    intro n
    have hImageEqBy_2 : PlaceWithZeroCondition ((a ^ (n + 1)).image j) := by
      obtain ⟨z, hz, hz0Impl⟩ := powMemPowPowNeZero a ha (n + 1)
      exact ⟨j z, Finset.mem_image_of_mem _ hz, (map_ne_zero j).2 hz0Impl⟩
    have htrImpl : algebraicIndependentEqZero (adjoin κ (Set.range lam)) (placeWithZero ((a ^ (n + 1)).image j)) = t := by
      rw [SubMatrixRelEqCases.adjoinEqTrdeg_4 hS hx1 (powEqTrdeg a h n), htKImpl]
    have h1 := finrankLeReplicate (κ := adjoin κ (Set.range lam)) (Φ := L) hImageEqBy_2 htKImpl htrImpl
    have hl' : ∀ c ∈ List.replicate t (a ^ (n + 1)), PlaceWithZeroCondition c := by
      intro c hc; rw [List.eq_of_mem_replicate hc]; exact powMemPowPowNeZero a ha (n + 1)
    have hl : ∀ c ∈ [b], PlaceWithZeroCondition c := by
      intro c hc; rw [List.mem_singleton.1 hc]; exact ⟨y₀, hy₀, hReplicate⟩
    have h2 := trdegSSupIdentity (l := [b]) (l' := List.replicate t (a ^ (n + 1))) hl hl' hReplicateEqBy
      (by rw [ht]; simp) hS
    rw [List.map_replicate] at h2
    rw [← h2, replicateIdentity a ha (n + 1) t [b] hl, unfoldLengthEqEq (List.perm_append_singleton b _)] at h1
    exact h1
  obtain ⟨q₀, hq₀⟩ := replicateLeFinrank (t := t + 1) ha ht h
  obtain ⟨q, hCastPosIdentity, hlt⟩ := powPos_22 t q₀ c N M hc
  obtain ⟨n, hn⟩ : ∃ n, q + q₀ = n + 1 := ⟨q + q₀ - 1, by omega⟩
  have hm : c * (n + 1) * Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (((a ^ (n + 1)).image j : Finset L) : Set L)) <
        Module.finrank κ (Submodule.span κ ((a ^ (n + 1) : Finset Φ) : Set Φ)) := by
    have h1 := Nat.mul_le_mul_left (c * (n + 1)) (upper n)
    have h2 := hq₀ q
    rw [hn] at hlt h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  obtain ⟨P, hP0, hPc⟩ := SubMatrixRelEqCases.pNeCoeff hS hi hx (a ^ (n + 1)) (c * (n + 1)) hm
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hP0
  refine ⟨n + 1, P.coeff α, Nat.succ_pos n, hα, fun O hO => ?_⟩
  have hbx : ∀ y ∈ b, ∃ s : b, (s : Φ) = y := fun y hy => ⟨⟨y, hy⟩, rfl⟩
  exact (valuationLeSup_2 O hO (fun y : b => (y : Φ)) b (a ^ (n + 1)) hbx (c * (n + 1)) P hPc α hα).trans
    (supBound_4 O a (n + 1))

end
end ValuationHeightToolkit
