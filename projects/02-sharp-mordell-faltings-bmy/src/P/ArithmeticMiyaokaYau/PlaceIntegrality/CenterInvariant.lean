import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace algebraMapIntermediateField_2

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
theorem valuationEqWithZero (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  have h : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [PlaceImpl.valuationIdentity, P.R.zero_mem, h]

omit [IrreducibleSubmoduleCondition k F] in
theorem leTransInProof {P : PlaceImpl k F} {m n : ℤ} {a : F} (h : P.oneLeFinrank n a) (hmn : m ≤ n) : P.oneLeFinrank m a :=
  h.imp_right fun h => hmn.trans h

theorem unfoldMapNeg (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {n : ℤ} {a : F} (h : P.oneLeFinrank n a) : P.oneLeFinrank n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.unfoldVAdd k F P _ _ (by simp) ha, L.ratFunc k F P (-1) (by norm_num)]
  simpa using h

theorem subEqAddNeg (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {n : ℤ} {a b : F} (ha : P.oneLeFinrank n a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]; exact L.addValuationWithTop k F P n a (-b) ha (unfoldMapNeg L hb)

theorem algebraMapInProof_4 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (c : k) : P.oneLeFinrank 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.ratFunc k F P c hc]

theorem aevalEqC (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {a : F} {c : k}
    (h : P.oneLeFinrank 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.oneLeFinrank 0 a := by
    have := L.addValuationWithTop k F P 0 _ _ (leTransInProof h (by norm_num)) (algebraMapInProof_4 L P c)
    simpa using this
  have h2 := subEqAddNeg L h (L.ratFunc_2 k F P a h0)
  by_contra hNeInProof
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr hNeInProof
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.ratFunc k F P _ hd] at h2; norm_num at h2

theorem orderIdentity (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := L.unfoldVAdd k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.valuationIdentity (1 : F) = 0 := by simpa using L.ratFunc k F P 1 one_ne_zero
  omega

theorem derivWeierstrassPNeZero (L : CardInjectiveSupportMonomialPrimes) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.frameCondition k F t ht
  intro h0
  have e := L.derivationCondition k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem tNeAlgebraMap_5 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {t : F} (ht : P.valuationIdentity t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [valuationEqWithZero] at ht
  · rw [L.ratFunc k F P c hc] at ht; norm_num at ht

theorem valueEqZero_625 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {t : F} (ht : P.valuationIdentity t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.aevalEqZero_4 t i 1 = 0 := by
  have h := (L.ratFunc_21 k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem centerInvariant (L : CardInjectiveSupportMonomialPrimes) (Φ : Frame k F) (P : PlaceImpl k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.valuationIdentity (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : IrreducibleSubmoduleCondition k F).charZeroInProof
  set w := Φ.x - algebraMap k F c with starInProof_8
  have hDw : Φ.D w = 1 := by simp [starInProof_8, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at hDw; simp at hDw
  obtain ⟨t, ht⟩ := L.ratFunc_3 k F P
  rw [L.ratFunc_9 k F Φ P t ht, neg_ne_zero]
  intro hDt
  have hSumNonnegIdentity_2 := derivWeierstrassPNeZero L Φ (tNeAlgebraMap_5 L ht)
  have c1 := (L.ratFunc_17 k F P t (Φ.D t) ht hSumNonnegIdentity_2).2
  rw [hDt] at c1
  have c2 := (L.ratFunc_17 k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.ratFunc_11 k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [hDw, hDt, hw, valueEqZero_625 L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have heImpl : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 heImpl) c2 hE.symm

end Key

theorem equivLeCard (T : Finset AlgebraicClosureCarrier) : ∃ m : ℤ, (m : AlgebraicClosureCarrier) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : AlgebraicClosureCarrier))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem evalIff_21 (β : AlgebraicClosureCarrier) : β ∈ ((minpoly ℚ β).aroots AlgebraicClosureCarrier).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem valueNeZero_327 {β a : AlgebraicClosureCarrier} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots AlgebraicClosureCarrier).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := AlgebraicClosureCarrier) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ AlgebraicClosureCarrier).injective (by simpa using this)

theorem minpolyMembership {β a : AlgebraicClosureCarrier} (F : Type) [Field F] [Algebra F AlgebraicClosureCarrier] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier)
    (ha : a ∈ ((minpoly ℚ β).aroots AlgebraicClosureCarrier).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots AlgebraicClosureCarrier).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end algebraMapIntermediateField_2

theorem algebraMapIntermediateField_2 : FrameConditionSchemeCondition_4 := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, hzcImpl, hzρ⟩ : ∃ z : K, (∀ c : AlgebraicClosureCarrier, z ≠ algebraMap AlgebraicClosureCarrier K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have hallImpl : ∀ i, C.z i ∈ (⊥ : IntermediateField AlgebraicClosureCarrier K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField AlgebraicClosureCarrier K) ≤ ⊥ := by
      rw [← C.finsuppEqAdd.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hallImpl i)
    obtain ⟨x, hx, _⟩ := (inferInstance : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K).heightOneSpectrumEqAsIdeal
    have hm : x ∈ (⊥ : IntermediateField AlgebraicClosureCarrier K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D0Impl, hD0⟩ := L.frameCondition AlgebraicClosureCarrier K z hzcImpl
  let hPeriodicIdentity_4 : Frame AlgebraicClosureCarrier K := ⟨z, D0Impl, hD0⟩
  obtain ⟨lam, hlam⟩ := algebraMapIntermediateField_2.equivLeCard (hPeriodicIdentity_4.K.support.image fun P => P.val z)
  obtain ⟨w, starInProof_8⟩ : ∃ w : K, w = z - algebraMap AlgebraicClosureCarrier K (lam : AlgebraicClosureCarrier) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => hzcImpl lam (sub_eq_zero.mp (starInProof_8 ▸ h))
  have valuationWithZero_4 : ∀ P : PlaceImpl AlgebraicClosureCarrier K, P.oneLeFinrank (-1) w⁻¹ := by
    intro P
    right
    rw [algebraMapIntermediateField_2.orderIdentity L P hw0]
    by_contra h
    have h2 : 2 ≤ P.valuationIdentity w := by omega
    have hK := algebraMapIntermediateField_2.centerInvariant L hPeriodicIdentity_4 P (lam : AlgebraicClosureCarrier) h2 (by rw [starInProof_8])
    apply hlam
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, algebraMapIntermediateField_2.aevalEqC L (Or.inr ?_)⟩
    rw [← starInProof_8]; omega
  have hAlgebraMapDistinct_25 : ∀ c : AlgebraicClosureCarrier, w⁻¹ ≠ algebraMap AlgebraicClosureCarrier K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply hzcImpl (c⁻¹ + lam)
    have e : w = algebraMap AlgebraicClosureCarrier K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, starInProof_8]; ring
  obtain ⟨D1, hD1⟩ := L.frameCondition AlgebraicClosureCarrier K w⁻¹ hAlgebraMapDistinct_25
  let complexInProof_23 : Frame AlgebraicClosureCarrier K := ⟨w⁻¹, D1, hD1⟩
  let T := complexInProof_23.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, hmuImpl⟩ := algebraMapIntermediateField_2.equivLeCard (T.image Neg.neg)
  let x : K := algebraMap AlgebraicClosureCarrier K (mu : AlgebraicClosureCarrier) + w⁻¹
  have hDx : D1 x = 1 := by simp [x, hD1]
  let X : Frame AlgebraicClosureCarrier K := ⟨x, D1, hDx⟩
  let B := T.image fun t => (mu : AlgebraicClosureCarrier) + t
  let S : Finset AlgebraicClosureCarrier := B.biUnion (fun β => ((minpoly ℚ β).aroots AlgebraicClosureCarrier).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, hFinsuppDistinct⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine algebraMapIntermediateField_2.valueNeZero_327 ?_ hFinsuppDistinct
      intro h0
      exact hmuImpl (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have hBoxIdentity_5 : ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, hFinsuppDistinct⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, algebraMapIntermediateField_2.minpolyMembership F γ hFinsuppDistinct⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset AlgebraicClosureCarrier).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → AlgebraicClosureCarrier := fun i => (S.equivFin.symm i : AlgebraicClosureCarrier)
  have hInjectiveEqSubtype_6 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have hbSImpl : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have hSb : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, asIdealEqP X + S.card, b,
    ⟨⟨hInjectiveEqSubtype_6, hS2, ?_, ?_⟩, ⟨hInjectiveEqSubtype_6, fun i => hS0 _ (hbSImpl i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy hIsIntegralIdentity
    refine hSb _ ?_
    have h1 : y.oneLeFinrank 0 w⁻¹ := by
      have := algebraMapIntermediateField_2.subEqAddNeg L hy (algebraMapIntermediateField_2.algebraMapInProof_4 L y (mu : AlgebraicClosureCarrier))
      simpa [X, x] using this
    have hvImpl : y.val X.x = (mu : AlgebraicClosureCarrier) + y.val w⁻¹ := by
      apply algebraMapIntermediateField_2.aevalEqC L
      have := L.ratFunc_2 AlgebraicClosureCarrier K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr hIsIntegralIdentity, rfl⟩
    rw [hvImpl]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, algebraMapIntermediateField_2.evalIff_21 _⟩)
  · intro y
    exact L.addValuationWithTop AlgebraicClosureCarrier K y (-1) _ _
      (algebraMapIntermediateField_2.leTransInProof (algebraMapIntermediateField_2.algebraMapInProof_4 L y _) (by norm_num)) (valuationWithZero_4 y)
  · intro γ i
    obtain ⟨j, hj⟩ := hSb _ (hBoxIdentity_5 γ _ (hbSImpl i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, starInProof_8, map_add, map_sub, map_inv₀, hzρ]

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
