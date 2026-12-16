import P.TranscendenceValuations.ValuationHeightBounds.Place

namespace FunctionFieldHeights
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ]
  [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L] [Field M] [Algebra k M] [IrreducibleSubmoduleCondition k M]

theorem finiteDimensionalFieldRange (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
  have := finiteDimensionalInProof_2 (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem subgroupEquivEqApp (φ : E →ₐ[k] L) (w : PlaceImpl k L) :
    ∃ p : PlaceImpl k E × ℕ, 0 < p.2 ∧ ∀ u, w.valuationIdentity (φ u) = p.2 * p.1.valuationIdentity u := by
  obtain ⟨v, hvImpl⟩ := valuationEqIdeal (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.valuationIff_10.1 (φ.commutes c ▸ w.algebraMapInProof_4 c : w.WithTopCondition (φ (algebraMap k E c)) 0)) fun h0 => by
      have := finiteDimensionalFieldRange φ
      simpa using (w.valuationIff_3 (inv_ne_zero w.valuationIdentityNeZero_2)).1 (w.valuationIff_10.2 (uMemO
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.WithTopCondition (φ u) 0 ↔ v.WithTopCondition u 0 := fun u => w.valuationIff_10.trans (hvImpl u)
  have h2 := (h1 v.valuationIdentity_2⁻¹).not.2 (by simp [v.valuationIdentityIff_4, v.valuationIdentityNeZero_2])
  rw [w.valuationIdentityIff_4, not_or, map_inv₀, w.orderIdentity] at h2
  refine ⟨(v, (w.valuationIdentity (φ v.valuationIdentity_2)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.valuationIdentityIdentity_61 (φ : E →+* L) w (fun u => (h1 u).2) u


def finrankBound (φ : E →ₐ[k] L) (w : PlaceImpl k L) : PlaceImpl k E := (subgroupEquivEqApp φ w).choose.1
def comapDistinct (φ : E →ₐ[k] L) (w : PlaceImpl k L) : ℕ := (subgroupEquivEqApp φ w).choose.2

theorem comapDistinctPos (φ : E →ₐ[k] L) (w : PlaceImpl k L) : 0 < comapDistinct φ w := (subgroupEquivEqApp φ w).choose_spec.1
theorem valuationIdentityEqComapDistinct (φ : E →ₐ[k] L) (w : PlaceImpl k L) (u : E) : w.valuationIdentity (φ u) = comapDistinct φ w * (finrankBound φ w).valuationIdentity u :=
  (subgroupEquivEqApp φ w).choose_spec.2 u

theorem comapDistinctIffFinrankBound (φ : E →ₐ[k] L) (w : PlaceImpl k L) (u : E) (n : ℤ) :
    w.WithTopCondition (φ u) (comapDistinct φ w * n) ↔ (finrankBound φ w).WithTopCondition u n := by
  rw [PlaceImpl.valuationIdentityIff_4, PlaceImpl.valuationIdentityIff_4, valuationIdentityEqComapDistinct, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast comapDistinctPos φ w)]

theorem finrankBoundIff_3 (φ : E →ₐ[k] L) (w : PlaceImpl k L) (u : E) : w.WithTopCondition (φ u) 1 ↔ (finrankBound φ w).WithTopCondition u 1 := by
  rw [PlaceImpl.valuationIdentityIff_4, PlaceImpl.valuationIdentityIff_4, valuationIdentityEqComapDistinct, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast comapDistinctPos φ w))

theorem finrankBoundIff_4 (φ : E →ₐ[k] L) (w : PlaceImpl k L) (u : E) : w.WithTopCondition (φ u) 0 ↔ (finrankBound φ w).WithTopCondition u 0 := by
  simpa using comapDistinctIffFinrankBound φ w u 0
theorem finrankBoundIdentity_7 (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : PlaceImpl k M) : finrankBound (ψ.comp φ) w = finrankBound φ (finrankBound ψ w) := PlaceImpl.sIdentity_3 fun u hu =>
  (finrankBoundIff_4 φ _ u).1 ((finrankBoundIff_4 ψ w _).1 ((finrankBoundIff_4 (ψ.comp φ) w u).2 hu))

theorem finiteDimensionalFieldRange_2 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := finiteDimensionalFieldRange φ

theorem valuePos_67 (φ : E →ₐ[k] L) : 0 < finrankLeMinpoly φ := by
  have := finiteDimensionalFieldRange φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem finrankBoundIdentity_57 (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (PlaceImpl k L),
      (∀ w, w ∈ T ↔ finrankBound φ w = placeInProof_9 h p) ∧ ∑ w ∈ T, comapDistinct φ w = finrankLeMinpoly φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = finrankLeMinpoly φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ valuePos_67 φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (placeInProof_9 h' P).WithTopCondition (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (PlaceImpl.algebraMapIff_3 _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, finrankBound φ (placeInProof_9 h' (f P)) = placeInProof_9 h p ∧ comapDistinct φ (placeInProof_9 h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (placeInProof_9 h' (f P)).valuationIdentity (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (placeInProof_9 h p).valuationIdentity u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : finrankBound φ (placeInProof_9 h' (f P)) = placeInProof_9 h p := (PlaceImpl.sIdentity_3 fun u hu =>
      (finrankBoundIff_4 φ _ u).1 ((PlaceImpl.valuationIdentityIff_4 _).2 (((PlaceImpl.valuationIdentityIff_4 _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (placeInProof_9 h' (f P)).bNeMvPolynomial
        ((PlaceImpl.valuationIff_10 _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (valuationIdentityEqComapDistinct φ _ _).symm.trans (h1 (placeInProof_9 h p).valuationIdentity_2)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => placeInProof_9 h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.vEqPlace h' fun b => w.valuationIff_10.2 (uMemO w.val.valuationSubring
      (fun r : R => w.valuationIff_10.1 ((finrankBoundIff_4 φ w (algebraMap R E r)).2
        (hw ▸ (PlaceImpl.valuationIff_10 _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((finrankBoundIff_3 φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, PlaceImpl.algebraMapIff_3]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show placeInProof_9 h' (f P) = placeInProof_9 h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem PlaceImpl.transcendentalInProof_10 (v : PlaceImpl k Φ) {u : Φ} (h : v.valuationIdentity u ≠ 0) : Transcendental k u :=
  transcendentalIffAlgebraMap.2 fun c e => h (by simp [e])

theorem polynomialEqIdeal (φ : E →ₐ[k] L) (v : PlaceImpl k E) : ∃ T : Finset (PlaceImpl k L),
    (∀ w, w ∈ T ↔ finrankBound φ w = v) ∧ ∑ w ∈ T, comapDistinct φ w = finrankLeMinpoly φ := by
  obtain ⟨_, _, -⟩ := isDedekindDomainIntegralClosure (v.transcendentalInProof_10 (u := v.valuationIdentity_2) (by simp))
  obtain ⟨p, hp⟩ := v.vEqPlace (algebraMapMembership v.valuationIdentity_2) fun b =>
    v.valuationSubringInProof_31 (v.valuationIdentityIff_4.2 (by simp)) b.2
  simpa only [← hp] using finrankBoundIdentity_57 φ (algebraMapMembership v.valuationIdentity_2) p

theorem heightOneSpectrumEqAsIdeal_2 (φ : E →ₐ[k] L) (v : PlaceImpl k E) : {w | finrankBound φ w = v}.Finite := let ⟨T, h, _⟩ := polynomialEqIdeal φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def detLogIff (φ : E →ₐ[k] L) (v : PlaceImpl k E) : Finset (PlaceImpl k L) := (heightOneSpectrumEqAsIdeal_2 φ v).toFinset
@[simp] theorem pairIff {φ : E →ₐ[k] L} {v : PlaceImpl k E} {w : PlaceImpl k L} : w ∈ detLogIff φ v ↔ finrankBound φ w = v := by
  simp [detLogIff]

theorem iocEqRange_3 (φ : E →ₐ[k] L) (v : PlaceImpl k E) : ∑ w ∈ detLogIff φ v, comapDistinct φ w = finrankLeMinpoly φ := by
  obtain ⟨T, h, h'⟩ := polynomialEqIdeal φ v
  rwa [show detLogIff φ v = T from Finset.ext fun w => pairIff.trans (h w).symm]

theorem surjectiveFinrankBound (φ : E →ₐ[k] L) : Function.Surjective (finrankBound φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((iocEqRange_3 φ v).trans_ne (valuePos_67 φ).ne')
  ⟨w, pairIff.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem finiteOfFinrankEqSuccIntermediate {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : IrreducibleSubmoduleCondition k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem xMemZ (u : Φ) : ∃ T : Finset (PlaceImpl k Φ),
    (∀ v, v ∈ T ↔ 0 < v.valuationIdentity u) ∧ ∑ v ∈ T, v.valuationIdentity u = asIdealEqP k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.transcendentalInProof_10 h.ne' hu, ?_⟩
    rw [asIdealEqP, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : IrreducibleSubmoduleCondition k k⟮u⟯ := finiteOfFinrankEqSuccIntermediate (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := isPrincipalIdealRingAdjoin_2 (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := finrankBoundIdentity_57 k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.valuationIdentity u = comapDistinct k⟮u⟯.val v := fun v hvImpl => by
    refine (valuationIdentityEqComapDistinct k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 hvImpl, PlaceImpl.valuationIdentity, show (placeInProof_9 h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun hvImpl => h3 v hvImpl ▸ Nat.cast_pos.2 (comapDistinctPos _ v), fun hvImpl => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, finrankLeMinpoly, fieldRange_val, asIdealEqP]⟩
  obtain ⟨P, hP⟩ := (finrankBound k⟮u⟯.val v).vEqPlace h fun b => (finrankBoundIff_4 _ v _).1
    (v.valuationSubringInProof_31 (v.valuationIdentityIff_4.2 (Or.inr hvImpl.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (finrankBoundIff_3 k⟮u⟯.val v (algebraMap _ _ x)).1 (v.valuationIdentityIff_4.2 (Or.inr hvImpl))
  rw [hP, PlaceImpl.algebraMapIff_3] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem placeDistinct_2 (u : Φ) : {v : PlaceImpl k Φ | v.valuationIdentity u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := xMemZ (k := k) u
  obtain ⟨T', h', -⟩ := xMemZ (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v hvImpl => ?_
  simpa [h, h'] using (lt_or_gt_of_ne hvImpl).symm

theorem placeIdentity_2 (u : Φ) : ∑ᶠ v : PlaceImpl k Φ, max (v.valuationIdentity u) 0 = asIdealEqP k u := by
  obtain ⟨T, h, h'⟩ := xMemZ (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v hvImpl => (h v).2 (by simpa using hvImpl), ← h']
  exact Finset.sum_congr rfl fun v hvImpl => max_eq_left ((h v).1 hvImpl).le

theorem placeIdentity (u : Φ) : ∑ᶠ v : PlaceImpl k Φ, max (-v.valuationIdentity u) 0 = asIdealEqP k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := placeIdentity_2 (k := k) u⁻¹
  rw [asIdealEqP, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [PlaceImpl.orderIdentity, asIdealEqP] using h1

theorem hasFiniteSupportGtMax_2 (u : Φ) : Function.HasFiniteSupport fun v : PlaceImpl k Φ => max (v.valuationIdentity u) 0 :=
  (placeDistinct_2 u).subset fun v hvImpl h => hvImpl (by simp [h])
theorem hasFiniteSupportGtMax (u : Φ) : Function.HasFiniteSupport fun v : PlaceImpl k Φ => max (-v.valuationIdentity u) 0 :=
  (placeDistinct_2 u).subset fun v hvImpl h => hvImpl (by simp [h])
theorem placeEqZero (u : Φ) : ∑ᶠ v : PlaceImpl k Φ, v.valuationIdentity u = 0 := by
  rw [← sub_self (asIdealEqP k u : ℤ)]
  nth_rw 1 [← placeIdentity_2]
  rw [← placeIdentity, ← finsum_sub_distrib (hasFiniteSupportGtMax_2 u) (hasFiniteSupportGtMax u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem PlaceImpl.placeNegNeg (v : PlaceImpl k Φ) (y : ι → Φ) (i : ι) : v.WithTopCondition (y i) (v.logUniv_3 y) := by
  rw [PlaceImpl.WithTopCondition, PlaceImpl.logUniv_3, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem PlaceImpl.valuationIdentityDistinct_3 (v : PlaceImpl k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.valuationIdentity (y i) = v.logUniv_3 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [PlaceImpl.logUniv_3, hi, PlaceImpl.valuationIdentity]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem PlaceImpl.valuationIdentityIdentity_43 (v : PlaceImpl k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.logUniv_3 (c • y) = v.valuationIdentity c + v.logUniv_3 y := by
  obtain ⟨i, h1, h2⟩ := v.valuationIdentityDistinct_3 hy
  obtain ⟨j, h3, h4⟩ := v.valuationIdentityDistinct_3 (smul_ne_zero hc hy)
  have h5 := (v.valuationIff_3 (mul_ne_zero hc h1)).1 (v.placeNegNeg (c • y) i)
  have h6Impl := (v.valuationIff_3 h3).1 ((v.valuationIdentity_16 c).mul (v.placeNegNeg y j))
  rw [v.orderIdentity_2 hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem valueEqZero_631 (v : PlaceImpl k Φ) : v.logUniv_3 (0 : ι → Φ) = 0 := by
  rw [PlaceImpl.logUniv_3, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem placeDistinct_4 (y : ι → Φ) : {v : PlaceImpl k Φ | v.logUniv_3 y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, valueEqZero_631]
  exact (Set.finite_iUnion fun i => placeDistinct_2 (y i)).subset fun v hvImpl =>
    let ⟨i, _, h⟩ := v.valuationIdentityDistinct_3 hy; Set.mem_iUnion.2 ⟨i, h.trans_ne hvImpl⟩

theorem hasFiniteSupportGtValuation (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : PlaceImpl k Φ => v.valuationIdentity c - v.logUniv_3 y :=
  ((placeDistinct_2 c).union (placeDistinct_4 y)).subset (Function.support_sub _ _)
theorem placeIdentity_5 (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : PlaceImpl k Φ, (v.valuationIdentity c - v.logUniv_3 y) := by
  rw [finsum_sub_distrib (placeDistinct_2 c) (placeDistinct_4 y), placeEqZero, ht, finsum_neg_distrib, zero_sub]
theorem placeIdentityFinsumCongrEq (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [placeIdentity_5 _ c, ht]
  exact finsum_congr fun v => by rw [v.valuationIdentityIdentity_43 hy hc]; ring

theorem valueNonneg_2 (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, valueEqZero_631]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact placeIdentity_5 (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.valuationIff_3 hi).1 (v.placeNegNeg y i))

theorem hasFiniteSupportGtComapDistinct (φ : E →ₐ[k] L) {f : PlaceImpl k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => comapDistinct φ w * f (finrankBound φ w) :=
  (Set.Finite.preimage' hf fun v _ => heightOneSpectrumEqAsIdeal_2 φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem comapDistinctEqSum (φ : E →ₐ[k] L) {f : PlaceImpl k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, comapDistinct φ w * f (finrankBound φ w) = finrankLeMinpoly φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (detLogIff φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), pairIff.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((pairIff.1 h1).symm.trans (pairIff.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← iocEqRange_3 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [pairIff.1 hw]
theorem placeIdentityValueNonnegLe {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : PlaceImpl k Φ, v.valuationIdentity u < 0 → v.logUniv_3 y ≤ v.valuationIdentity (y j) + v.valuationIdentity u) :
    (asIdealEqP k u : ℤ) ≤ ht k y := by
  rw [← placeIdentity]
  by_cases hu : u = 0
  · simpa [hu] using valueNonneg_2 y
  rw [placeIdentity_5 _ (y j)]
  refine finsum_le_finsum (hasFiniteSupportGtMax u) (hasFiniteSupportGtValuation _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.valuationIff_3 (h hu).1).1 (v.placeNegNeg y j)
  simp only
  omega
theorem toAlgebraFinrankEq (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = finrankLeMinpoly φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, valueEqZero_631]
  rw [ht, ht, ← comapDistinctEqSum φ ((placeDistinct_4 y).subset fun v hvImpl => neg_ne_zero.1 hvImpl)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (finrankBound φ w).valuationIdentityDistinct_3 hy
  obtain ⟨j, h3, h4⟩ := w.valuationIdentityDistinct_3 (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.valuationIff_3 ((map_ne_zero φ).2 h1)).1 (w.placeNegNeg (fun i => φ (y i)) i)
  have h6Impl := (w.valuationIff_3 h3).1 ((comapDistinctIffFinrankBound φ w _ _).2 ((finrankBound φ w).placeNegNeg y j))
  rw [valuationIdentityEqComapDistinct, h2] at h5
  linarith

theorem divNeZeroIffLe (y : ι → Φ) (i j : ι) : (asIdealEqP k (y i / y j) : ℤ) ≤ ht k y := placeIdentityValueNonnegLe fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.valuationIdentityIdentity_2 hi hj] using (v.valuationIff_3 hi).1 (v.placeNegNeg y i)⟩

theorem sumBound_54 (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (asIdealEqP k (y i / y j) : ℤ) := by
  simp only [← placeIdentity]
  rw [placeIdentity_5 _ (y j), sum_finsum_comm _ _ fun i _ => hasFiniteSupportGtMax (y i / y j)]
  refine finsum_le_finsum (hasFiniteSupportGtValuation _ _) ((Set.finite_iUnion fun i => hasFiniteSupportGtMax (y i / y j)).subset
    fun v hvImpl => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.valuationIdentityDistinct_3 (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.valuationIdentity (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.valuationIdentityIdentity_2 h1 hj, h2]

theorem existsMaxImageUnivLe {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (asIdealEqP k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine placeIdentityValueNonnegLe fun hu => ⟨a0, fun v hvImpl => ?_⟩
  have h1 : v.WithTopCondition (a j * u ^ (j : ℕ)) (v.logUniv_3 a + ((j : ℕ) - 1) * v.valuationIdentity u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (PlaceImpl.WithTopCondition.mprInProof fun i hi => ?_).existsCharZeroIsAlgClosed
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.placeNegNeg a i).mul ((v.valuationIdentity_16 u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) hvImpl.le))
  rw [v.valuationIff_3 (mul_ne_zero a0 (pow_ne_zero _ hu)), v.orderIdentity_2 a0 (pow_ne_zero _ hu), v.orderIdentity_3] at h1
  linarith

theorem placeIdentity_3 (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : PlaceImpl k Φ, v.logUniv_3 y = min (v.valuationIdentity (∑ i, c i • y i)) 0) ∧ (asIdealEqP k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (placeDistinct_4 (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : PlaceImpl k Φ | v.logUniv_3 y ≠ 0} => (⟨⟨⟨{u | v.1.WithTopCondition u (v.1.logUniv_3 y + 1)}, PlaceImpl.WithTopCondition.add⟩,
      v.1.genInProof_2 _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.valuationIdentityDistinct_3 (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.WithTopCondition (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.valuationIff_3 h1] at h3
      omega
  have key : ∀ v : PlaceImpl k Φ, v.logUniv_3 y = min (v.valuationIdentity (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.valuationIdentityIff_4.1 (PlaceImpl.WithTopCondition.mprInProof (s := Finset.univ) fun i _ => (v.placeNegNeg y i).smul (c i))
    have h2 : v.logUniv_3 y ≤ 0 := by simpa [hb, v.valuationIdentityIff_4] using v.placeNegNeg y b
    by_cases h : v.logUniv_3 y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.WithTopCondition (∑ i, c i • y i) (v.logUniv_3 y + 1) := hc ⟨v, h⟩
      rw [v.valuationIdentityIff_4, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (placeIdentity _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end FunctionFieldHeights
