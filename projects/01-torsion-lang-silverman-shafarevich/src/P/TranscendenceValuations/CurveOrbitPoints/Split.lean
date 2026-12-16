import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff

namespace FunctionFieldHeights
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ]
  [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L]

namespace KerIdealSqIsAlgebraicRingHomIffOfTheory

omit [IsAlgClosed k] in
theorem isIntegralDistinct_2 : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem valueEqZero_1396 {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := finiteDimensionalInProof_2 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem valueNeZero_326 {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (valueEqZero_1396 D ht h))

omit [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem transcendentalValuationIdentity (v : PlaceImpl k Φ) : Transcendental k v.valuationIdentity_2 := transcendentalIffAlgebraMap.2 fun c h => by
  have := v.valuationIdentityEqOne
  rw [h, v.algebraMapEqZero] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem ptsLeEval {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : PlaceImpl k Φ)
    (n : ℤ), v.WithTopCondition t 0 → v.WithTopCondition (D t) n → (∀ ω ∈ W, v.WithTopCondition (D ω) n) → ∀ u, v.WithTopCondition u 0 → v.WithTopCondition (D u) n := by
  classical
  have := finiteDimensionalInProof_2 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n hvImpl hDt hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.WithTopCondition b 0 := fun b hb => (isIntegralIffMonic ht b).1 hb v hvImpl
  have hmul : ∀ a b, v.WithTopCondition a 0 → v.WithTopCondition b 0 → v.WithTopCondition (D a) n → v.WithTopCondition (D b) n → v.WithTopCondition (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have hA0Impl : ∀ a ∈ Algebra.adjoin k {t}, v.WithTopCondition a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.WithTopCondition (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.genInProof_2 n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (hA0Impl x h1) (hA0Impl y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.WithTopCondition (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.genInProof_2 n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (hA0Impl _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.isHomogeneousNeAeval ht hvImpl hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine PlaceImpl.WithTopCondition.aInProof (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.WithTopCondition (D b) (0 + n)).intermediateFieldGt (hu.mul (hB ⟨r, hr⟩))
  · have h2 := PlaceImpl.WithTopCondition.intermediateFieldGt h hr1
    rw [sub_sub_cancel, v.valuationIff_3 one_ne_zero, v.valuationIdentityIffExp] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem valuationIdentity_120 (v : PlaceImpl k Φ) (n : ℤ) : v.WithTopCondition (v.valuationIdentity_2 ^ n) n := by simpa using v.valuationIdentity_16 (v.valuationIdentity_2 ^ n)

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem split (v : PlaceImpl k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.valuationIdentity_2 ^ (-1 : ℤ) * D v.valuationIdentity_2) + v.valuationIdentity_2 ^ n * D (u * v.valuationIdentity_2 ^ (-n)) := by
  have h0 := v.valuationIdentityNeZero_2
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem qMemV {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := isIntegralDistinct_2 (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (valueNeZero_326 hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem aevalLeTotalDegree (t : Φ) (c : k) : asIdealEqP k (t - algebraMap k Φ c) = asIdealEqP k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem cIdentity_53 {v : PlaceImpl k Φ} {t : Φ} {c c' : k} (h : v.WithTopCondition (t - algebraMap k Φ c) 1)
    (h' : v.WithTopCondition (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.intermediateFieldGt h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMapIff_6, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem monoZeroLeOne {v : PlaceImpl k Φ} {t : Φ} {c : k} (h : v.WithTopCondition (t - algebraMap k Φ c) 1) : v.WithTopCondition t 0 := by
  simpa using (h.mono zero_le_one).add (v.algebraMapInProof_4 c)

end KerIdealSqIsAlgebraicRingHomIffOfTheory
open KerIdealSqIsAlgebraicRingHomIffOfTheory

theorem valueNeZero_79 : aevalEqPolynomial k Φ ≠ 0 := by
  rw [aevalEqPolynomial, dif_pos isIntegralDistinct_2]
  exact isIntegralDistinct_2.choose_spec

theorem algebraMapIff_16 {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => valueNeZero_326 hD (transcendentalIffAlgebraMap.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem PlaceImpl.valuationIdentityExistsLe (v : PlaceImpl k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.WithTopCondition u 0) : v.WithTopCondition (D u) (v.valuationIdentityIdentity_17 D) := by
  obtain ⟨W, hW⟩ := ptsLeEval (transcendentalValuationIdentity v)
  have h1 : v.WithTopCondition v.valuationIdentity_2 1 := by simpa using valuationIdentity_120 v 1
  have hτ : v.WithTopCondition (D v.valuationIdentity_2) (v.valuationIdentityIdentity_17 D) := v.valuationIdentity_16 _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.valuationIdentityIdentity_17 D - v.valuationIdentity (D ω)).toNat
  have h2 := hW D v (v.valuationIdentityIdentity_17 D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.valuationIdentity_16 _).mono (by have : (v.valuationIdentityIdentity_17 D - v.valuationIdentity (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.bNeMvPolynomial ha
    have h3 := hc.mul (valuationIdentity_120 v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.algebraMapInProof_4 _).mul (h3.mul hτ)).mono (by omega)).add (((valuationIdentity_120 v 1).mul (h2 _ h3)).mono (by omega))

theorem PlaceImpl.valuationIdentityMono (v : PlaceImpl k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.WithTopCondition u n) :
    v.WithTopCondition (D u) (n - 1 + v.valuationIdentityIdentity_17 D) := by
  rw [split v D u n]
  have hτ : v.WithTopCondition (D v.valuationIdentity_2) (v.valuationIdentityIdentity_17 D) := v.valuationIdentity_16 _
  exact (((v.algebraMapInProof_4 _).mul ((hu.mul (valuationIdentity_120 v (-1))).mul hτ)).mono (by omega)).add
    (((valuationIdentity_120 v n).mul (v.valuationIdentityExistsLe D ((hu.mul (valuationIdentity_120 v (-n))).mono (by omega)))).mono (by omega))

theorem PlaceImpl.valuationIdentityDistinct_4 (v : PlaceImpl k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.valuationIdentity u ≠ 0) :
    D u ≠ 0 ∧ v.valuationIdentity (D u) = v.valuationIdentity u - 1 + v.valuationIdentityIdentity_17 D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.valuationEqWithZero)
  have hτ := valueNeZero_326 hD (transcendentalValuationIdentity v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.valuationIdentityNeZero_2
  have hn : algebraMap k Φ (v.valuationIdentity u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.WithTopCondition (D u) (v.valuationIdentity u + v.valuationIdentityIdentity_17 D) := fun h => by
    have h3 := h.intermediateFieldGt ((valuationIdentity_120 v (v.valuationIdentity u)).mul
      (v.valuationIdentityExistsLe D (((v.valuationIdentity_16 u).mul (valuationIdentity_120 v (-v.valuationIdentity u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.valuationIdentity u)) |>.symm, v.valuationIff_3 (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.orderIdentity_2 hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.orderIdentity_2 (mul_ne_zero hu0 h1) hτ, v.orderIdentity_2 hu0 h1, v.algebraMapEqZero,
      v.valuationIdentityIdentity, v.valuationIdentityEqOne, PlaceImpl.valuationIdentityIdentity_17] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.genInProof_2 _)
  have h4 := (v.valuationIff_3 h0).1 (v.valuationIdentityMono D (v.valuationIdentity_16 u))
  rw [v.valuationIff_3 h0] at h2
  exact ⟨h0, by omega⟩

theorem placeDistinct_3 (D : Derivation k Φ Φ) : {v : PlaceImpl k Φ | v.valuationIdentityIdentity_17 D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, PlaceImpl.valuationIdentityIdentity_17]
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := ptsLeEval ht
  refine (((placeDistinct_2 (k := k) t).union (placeDistinct_2 (D t))).union
    (W.finite_toSet.biUnion fun ω _ => placeDistinct_2 (D ω))).subset fun v hvImpl => by_contra fun h => hvImpl ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.WithTopCondition t 0 := h.1.1 ▸ v.valuationIdentity_16 t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.valuationIdentity_16 _) (fun ω hω => h.2 ω hω ▸ v.valuationIdentity_16 _) v.valuationIdentity_2
    ((by simpa using valuationIdentity_120 v 1 : v.WithTopCondition v.valuationIdentity_2 1).mono zero_le_one)
  have h2 := (v.valuationIff_3 (valueNeZero_326 hD ht)).1 (v.valuationIdentityExistsLe D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.valuationIff_3 (valueNeZero_326 hD (transcendentalValuationIdentity v))).1 h1)

theorem aevalIdentityEqCard {D : Derivation k Φ Φ} (hD : D ≠ 0) : aevalIdentity_3 k Φ = ∑ᶠ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 D := by
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
  have h0 := valueNeZero_326 (valueNeZero_79 (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (valueNeZero_326 hD ht) h0
  have h1 : ∀ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 D = v.valuationIdentity (D t / aevalEqPolynomial k Φ t) + v.valuationIdentityIdentity_17 (aevalEqPolynomial k Φ) := fun v => by
    have h2 : D v.valuationIdentity_2 = D t / aevalEqPolynomial k Φ t * aevalEqPolynomial k Φ v.valuationIdentity_2 := sub_eq_zero.1
      (valueEqZero_1396 (D - (D t / aevalEqPolynomial k Φ t) • aevalEqPolynomial k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.valuationIdentity_2)
    rw [PlaceImpl.valuationIdentityIdentity_17, h2, v.orderIdentity_2 hg (valueNeZero_326 valueNeZero_79 (transcendentalValuationIdentity v)), PlaceImpl.valuationIdentityIdentity_17]
  rw [finsum_congr h1, finsum_add_distrib (placeDistinct_2 _) (placeDistinct_3 _), placeEqZero, zero_add, aevalIdentity_3]

theorem comapDistinctLeAevalIdentity (φ : E →ₐ[k] L) (S : Finset (PlaceImpl k L)) :
    ∑ w ∈ S, ((comapDistinct φ w : ℤ) - 1) ≤ finrankLeMinpoly φ * aevalIdentity_3 k E - aevalIdentity_3 k L := by
  classical
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
  obtain ⟨D, hD, hDt⟩ := qMemV ht
  obtain ⟨D', hD', hPeriodPairIdentity_4⟩ := qMemV (k := k) (t := φ t) (transcendentalIffAlgebraMap.2 fun c h =>
    transcendentalIffAlgebraMap.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (valueEqZero_1396 (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [hDt, hPeriodPairIdentity_4, map_one, sub_self]
  have key : ∀ w, (comapDistinct φ w : ℤ) - 1 = comapDistinct φ w * (finrankBound φ w).valuationIdentityIdentity_17 D - w.valuationIdentityIdentity_17 D' := fun w => by
    have h1 := valuationIdentityEqComapDistinct φ w (finrankBound φ w).valuationIdentity_2
    have h2 := comapDistinctPos φ w
    rw [PlaceImpl.valuationIdentityEqOne, mul_one] at h1
    have h3 := (w.valuationIdentityDistinct_4 hD' (u := φ (finrankBound φ w).valuationIdentity_2) (by omega)).2
    rw [hcomm, valuationIdentityEqComapDistinct, h1] at h3
    rw [PlaceImpl.valuationIdentityIdentity_17, h3]
    ring
  obtain ⟨T, coefficientNormInProof, hT2Impl⟩ : ∃ T : Finset (PlaceImpl k E), (∀ v : PlaceImpl k E, v.valuationIdentityIdentity_17 D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.valuationIdentityIdentity_17 D' ≠ 0 → finrankBound φ w ∈ T :=
    ⟨(placeDistinct_3 D).toFinset ∪ (S ∪ (placeDistinct_3 D').toFinset).image (finrankBound φ),
      fun v hvImpl => Finset.mem_union_left _ ((placeDistinct_3 D).mem_toFinset.2 hvImpl), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (placeDistinct_3 D').mem_toFinset.2)))⟩
  have hmem : ∀ w, finrankBound φ w ∈ T → w ∈ T.biUnion (detLogIff φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, pairIff.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (detLogIff φ)) (fun w hw => hmem w (hT2Impl w (.inl hw)))
    fun w _ _ => by have := comapDistinctPos φ w; omega).trans (le_of_eq ?_)
  rw [aevalIdentityEqCard hD, aevalIdentityEqCard hD', finsum_eq_sum_of_support_subset _ (s := T) coefficientNormInProof,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (detLogIff φ)) fun w hw => hmem w (hT2Impl w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((pairIff.1 h1).symm.trans (pairIff.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← iocEqRange_3 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [pairIff.1 hw]

theorem aevalIdentityEqCard_4 : ∃ (t : Φ) (C : Finset k) (S : Finset (PlaceImpl k Φ)), Transcendental k t ∧
    (∀ v : PlaceImpl k Φ, ∀ c ∈ C, v.WithTopCondition (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      aevalIdentity_3 k Φ = S.card - ((C.card : ℤ) - 2) * asIdealEqP k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : PlaceImpl k Φ → k, ∀ v : PlaceImpl k Φ, v.WithTopCondition t 0 → v.WithTopCondition (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : PlaceImpl k Φ) (hvImpl : v.WithTopCondition t 0) => v.bNeMvPolynomial hvImpl
    exact ⟨r, hr⟩
  have hordImpl : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : PlaceImpl k Φ) (c : k),
      v.valuationIdentity (t - algebraMap k Φ c) ≠ 0 → v.valuationIdentityIdentity_17 D = 1 - v.valuationIdentity (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.valuationIdentityDistinct_4 hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.valuationIdentityIffExp] at this
    omega
  obtain ⟨t, ht, valuationWithZero_4⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : PlaceImpl k Φ, -1 ≤ v.valuationIdentity t := by
    obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, hDt⟩ := qMemV ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((placeDistinct_3 D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, transcendentalIffAlgebraMap.2 fun a h => transcendentalIffAlgebraMap.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.orderIdentity]
      by_contra h
      have h1 : v.WithTopCondition (t - algebraMap k Φ c) 1 := (v.valuationIdentity_16 _).mono (by omega)
      have h2 := hordImpl hD hDt v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (placeDistinct_3 D).mem_toFinset.2 (show v.valuationIdentityIdentity_17 D ≠ 0 by omega),
        cIdentity_53 (hr v (monoZeroLeOne h1)) h1⟩)
  obtain ⟨D, hD, hDt⟩ := qMemV ht
  obtain ⟨r, hr⟩ := hres t
  have hNeInProof : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendentalIffAlgebraMap.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 D ≠ 0 → r v ∈ C :=
    ⟨(placeDistinct_3 D).toFinset.image r, fun v hvImpl => Finset.mem_image_of_mem _ ((placeDistinct_3 D).mem_toFinset.2 hvImpl)⟩
  have hfin : {v : PlaceImpl k Φ | ∃ c ∈ C, v.WithTopCondition (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => placeDistinct_2 (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.valuationIff_3 (hNeInProof c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (PlaceImpl k Φ), ∀ v : PlaceImpl k Φ, v ∈ S ↔ ∃ c ∈ C, v.WithTopCondition (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : PlaceImpl k Φ) c, ¬ v.WithTopCondition (t - algebraMap k Φ c) 1 → max (v.valuationIdentity (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.valuationIff_3 (hNeInProof c)] at h
    omega
  have ht0Impl : t ≠ 0 := by simpa using hNeInProof 0
  have key : ∀ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 D = 2 * max (-v.valuationIdentity t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.valuationIdentity (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases hvImpl : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 hvImpl
      have h1 := (v.valuationIff_3 (hNeInProof c)).1 h
      have h2 := (v.valuationIff_3 ht0Impl).1 (monoZeroLeOne h)
      rw [if_pos hvImpl, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (cIdentity_53 h' h),
        hordImpl hD hDt v c (by omega)]
      omega
    · rw [if_neg hvImpl, Finset.sum_eq_zero fun c hc => hmax v c fun h => hvImpl ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.WithTopCondition t 0
      · have h1 := (v.valuationIff_3 ht0Impl).1 h0
        have h2 : v.valuationIdentityIdentity_17 D = 0 := by_contra fun h => hvImpl ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := hordImpl hD hDt v 0
        have h2 := valuationWithZero_4 v
        rw [v.valuationIff_3 ht0Impl] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, coefficientNormInProof, hT2Impl, coefficientNormMvPolynomial⟩ : ∃ T : Finset (PlaceImpl k Φ), S ⊆ T ∧ (∀ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 D ≠ 0 → v ∈ T) ∧
      ∀ v : PlaceImpl k Φ, v.valuationIdentity t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((placeDistinct_3 D).toFinset ∪ (placeDistinct_2 t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((placeDistinct_3 D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((placeDistinct_2 t).mem_toFinset.2 h))⟩
  have e1 := placeIdentity (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v hvImpl => coefficientNormMvPolynomial v fun h => hvImpl (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.valuationIdentity (t - algebraMap k Φ c)) 0 = asIdealEqP k t := fun c hc => by
    rw [← aevalLeTotalDegree t c, ← placeIdentity_2, finsum_eq_sum_of_support_subset _ (s := T) fun v hvImpl =>
      coefficientNormInProof ((hS v).2 ⟨c, hc, by_contra fun h => hvImpl (hmax v c h)⟩)]
  rw [aevalIdentityEqCard hD, finsum_eq_sum_of_support_subset _ (s := T) hT2Impl, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 coefficientNormInProof]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end FunctionFieldHeights
