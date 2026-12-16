import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace andAssoc

def PlacePrimrecSuccCondition_4 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  PlaceImpl ℂ v ∧ ∃ t, primrecSucc (v t) = 1

def ValuationPrimrecSuccCondition (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / finInf (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat

theorem cNeValuation {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem algebraMapLtOne_2 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => cNeValuation v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ g0Impl
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => g0Impl (Subtype.ext (by simp [e]))
  have h6Impl : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := h6Impl
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h8Impl := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h8Impl
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h8Impl

theorem pointsInProof_6 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : IsCurveFunctionField k L) :
    (pointsImpl k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => algebraMapLtOne_2 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem finiteDimensionalInProof_28 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let intermediateFieldRestrictScalars_2 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let intermediateFieldRestrictScalars := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ intermediateFieldRestrictScalars_2 := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toModule
  let : SMul F⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toSMul
  let : Algebra F⟮t₀⟯ intermediateFieldRestrictScalars := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ intermediateFieldRestrictScalars := Algebra.toModule
  let : SMul F⟮t₀⟯ intermediateFieldRestrictScalars := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ intermediateFieldRestrictScalars_2 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional intermediateFieldRestrictScalars_2 L := by
    unfold intermediateFieldRestrictScalars_2
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ intermediateFieldRestrictScalars L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ intermediateFieldRestrictScalars L
  have : IsScalarTower F⟮t⟯ intermediateFieldRestrictScalars_2 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ intermediateFieldRestrictScalars_2 L

theorem polynomialIdentity_117 {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem oneIdentity_482 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem algebraMapEqOne_60 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  oneIdentity_482 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (hvImpl.1 _) (hvImpl.2 c)

theorem eqOrNeSmulDefLe {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, algebraMapEqOne_60 hvImpl hc, one_mul]

theorem polynomialLeOne_11 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (eqOrNeSmulDefLe hvImpl _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem oneBound_365 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (polynomialAeval_26 : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have ht0Impl : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hlowImpl : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ ht0Impl) (fun i hi => ?_)
    refine (eqOrNeSmulDefLe hvImpl _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, algebraMapEqOne_60 hvImpl]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ hlowImpl),
    htop] at polynomialAeval_26
  exact absurd polynomialAeval_26 (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem oneBound_413 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {t : L} (ht1Impl : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact polynomialLeOne_11 hvImpl ht1Impl p
  obtain ⟨p, hpmImpl, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have hb0Impl : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero hpmImpl] at hn
    simp [hn] at hp
  have hlowImpl : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hb0Impl) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [hpmImpl.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ hlowImpl)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ hb0Impl this.symm

theorem integralClosureIff {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (hvImpl : PlacePrimrecSuccCondition_4 v) (polynomialAeval_26 : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have hq0Impl : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have ht1Impl := oneBound_365 hvImpl.1 t q hq0Impl polynomialAeval_26
  have hB := oneBound_413 hvImpl.1 ht1Impl
  refine ⟨hB, ?_⟩
  obtain ⟨mulSumProdUnivTwo, hbq⟩ := polynomialIdentity_117 t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra hNeInProof
    rw [not_or] at hNeInProof
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 hNeInProof.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 hNeInProof.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : mulSumProdUnivTwo ∈ P := by
      show v (mulSumProdUnivTwo : L) < 1
      rw [hbq]
      exact polynomialAeval_26
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact polynomialAeval_26


theorem isDedekindDomainAdjoin {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem mulEqPow_88 {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem withZeroNeZeroIffExistsEq_8 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs δ)
    (ho : primrecSucc γ = primrecSucc δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem primrecSuccIdentity_41 {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : primrecSucc (γ ^ k) = k * primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem primrecSuccPos_4 {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : logLeNatAbs γ = 0) : 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem primrecSuccEqZero_42 : primrecSucc (1 : Γ) = 0 := by
  unfold primrecSucc
  rw [dif_neg one_ne_zero]
  rfl

theorem isPrimeIff_4 {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra hNeInProof
    rw [not_or] at hNeInProof
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 hNeInProof.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 hNeInProof.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem vEqW_11 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (hvImpl : PlacePrimrecSuccCondition_4 v) (hw : PlacePrimrecSuccCondition_4 w)
    (integralClosureAdjoin : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, hbal, hLinearIndependentGt, -⟩ := isDedekindDomainAdjoin t ht hfd
  obtain ⟨P, hPp, hPv⟩ := isPrimeIff_4 integralClosureAdjoin
  have hMvPolynomialEqZero_2 : ∀ b, b ∈ P ↔ w b < 1 := fun b => (hPv b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (integralClosureAdjoin b) (not_lt.1 (fun h => hb ((hPv b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((hMvPolynomialEqZero_2 b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := hvImpl.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [primrecSucc] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact hb0Impl)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, primrecSuccEqZero_42] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, hBinEntropy_2, hrep⟩ := mulEqPow_88 P hP0
  have hpowImpl : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have hPowEqPolynomial_2 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := hpowImpl a ha0
    obtain ⟨m, hm1, hm2Impl⟩ := hpowImpl b hb0Impl
    have hv0Impl : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast hBinEntropy_2)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast hBinEntropy_2)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ hv0Impl, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 hm2Impl
  have hv0Impl : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast hBinEntropy_2)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast hBinEntropy_2)
  have subgroupZMod_3 : ∀ u : Valuation L Γ, PlacePrimrecSuccCondition_4 u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → primrecSucc (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have ht0Impl : t₁ ≠ 0 := by
      rintro rfl
      simp [primrecSucc] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ ht0Impl
    rw [hk, primrecSuccIdentity_41 h0] at ht₁
    have hpos := primrecSuccPos_4 h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine withZeroNeZeroIffExistsEq_8 hv0Impl hw0 (by rw [hvImpl.1.1, hw.1.1]) ?_
    rw [subgroupZMod_3 v hvImpl hv0Impl ((hPv p₀).1 hp₀) (fun x hx => (hPowEqPolynomial_2 x hx).imp fun _ h => h.1),
      subgroupZMod_3 w hw hw0 ((hMvPolynomialEqZero_2 p₀).1 hp₀) (fun x hx => (hPowEqPolynomial_2 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, hk1Impl, hk2Impl⟩ := hPowEqPolynomial_2 x hx
    rw [hk1Impl, hk2Impl, hg]

def multiplicativeInProof_4 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem monotoneMultiplicative_2 : Monotone multiplicativeInProof_4 := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem withZeroEqZero_2 (y : WithZero (Multiplicative ℤ)) :
    logLeNatAbs (WithZero.map' multiplicativeInProof_4 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold logLeNatAbs
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem primrecSuccEqMultiplicative (a : Multiplicative ℤ) :
    primrecSucc (WithZero.map' multiplicativeInProof_4 (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem primrecSuccIff_12 {γ : Γ} (hγ : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem primrecSuccIff_9 {γ : Γ} (hγ : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ < 1 ↔ 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem powIffPrimrecSucc_3 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, PlacePrimrecSuccCondition_4 v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ primrecSucc (v b)) := by
  obtain ⟨-, hbal, hLinearIndependentGt, -⟩ := isDedekindDomainAdjoin t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' multiplicativeInProof_4) (WithZero.map'_mono monotoneMultiplicative_2)
  have hlg : ∀ x, logLeNatAbs (v x) = 0 := fun x => withZeroEqZero_2 _
  have integralClosureAdjoin : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' multiplicativeInProof_4 (P'.intValuation b) := fun b => by
    show WithZero.map' multiplicativeInProof_4 (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hpowImpl : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ primrecSucc (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, integralClosureAdjoin, ← ha,
      primrecSuccEqMultiplicative, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have hValuationDistinct_7 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [primrecSuccIff_12 (hValuationDistinct_7 b hb) (hlg _)]
      have := (hpowImpl b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, hpowImpl⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [primrecSucc]
    · obtain ⟨b₁, hb₁⟩ := polynomialIdentity_117 t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := polynomialIdentity_117 t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, primrecSuccEqZero_42]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show primrecSucc (WithZero.map' multiplicativeInProof_4 _) = 1
    rw [hπ, WithZero.exp, primrecSuccEqMultiplicative]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [primrecSuccIff_9 (hValuationDistinct_7 b hb) (hlg _), ← pow_one P, hpowImpl b hb 1]
      simp only [Nat.cast_one]
      omega


def letIIntegralClosure_2 {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem letIIntegralClosure {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, hbal, -, hfin⟩ := isDedekindDomainAdjoin t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem integralClosureEqFinrank {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * letIIntegralClosure_2 P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, hbal, hLinearIndependentGt, hfin⟩ := isDedekindDomainAdjoin t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let adjoinMembership : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have hAevalIdentity_17 : φ q = adjoinMembership := rfl
  let pAImpl : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {adjoinMembership}
  have hCoeffMemComap : pAImpl = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : pAImpl.IsMaximal := hCoeffMemComap ▸ Ideal.map_isMaximal_of_equiv φ
  have hq0Impl : adjoinMembership ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : pAImpl ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hq0Impl
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have hFinrankEqNatDegree_2 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) pAImpl φ hCoeffMemComap).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have coeffInProof_55 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ adjoinMembership := fun b hb => Subtype.ext hb
  have hmapq : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) pAImpl =
        Ideal.span {algebraMap _ _ adjoinMembership} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      pAImpl = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset pAImpl (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver pAImpl ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [coeffInProof_55 b hb]
        have : adjoinMembership ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self adjoinMembership
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset pAImpl (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ pAImpl.ramificationIdx' P ∧ b ∉ P ^ (pAImpl.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [coeffInProof_55 b hb]
    have hspImpl : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) pAImpl ≤ P ^ n ↔ algebraMap _ _ adjoinMembership ∈ P ^ n :=
      fun n => by rw [hmapq, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, submoduleZMod_125⟩ := powIffPrimrecSucc_3 t ht hfd P hPp hP0
    have hb0Impl :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) adjoinMembership ≠ 0 :=
      fun h => hq0Impl (hAB (h.trans (map_zero _).symm))
    have hbdImpl : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) pAImpl ≤ P ^ k → k ≤ n :=
      ⟨(primrecSucc (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) adjoinMembership))).toNat, fun k hk => by
        have := (submoduleZMod_125 _ hb0Impl k).1 ((hspImpl k).1 hk)
        omega⟩
    refine ⟨(hspImpl _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec hbdImpl _ ((hspImpl _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find hbdImpl] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset pAImpl (integralClosure (Algebra.adjoin ℂ {t}) L),
      letIIntegralClosure_2 P = pAImpl.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ pAImpl) := Ideal.Quotient.field pAImpl
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ pAImpl) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ pAImpl) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ pAImpl) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ pAImpl) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ pAImpl), hFinrankEqNatDegree_2, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset pAImpl (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => pAImpl.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem oneIdentity_210 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : letIIntegralClosure_2 P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := letIIntegralClosure t ht hfd P hP hP0
  obtain ⟨-, hbal, -, -⟩ := isDedekindDomainAdjoin t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem finiteDimensionalEqFinrank_7 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (primrecSucc (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have hqe : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← hqe]
  obtain ⟨⟨t₀, h₀, hMultiplicative_24⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := finiteDimensionalInProof_28 t₀ t h₀ hMultiplicative_24 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := integralClosureEqFinrank t ht hfd _ hq
  obtain ⟨mulSumProdUnivTwo, hbq⟩ := polynomialIdentity_117 t (Polynomial.X - Polynomial.C a)
  have hb0Impl : mulSumProdUnivTwo ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    powIffPrimrecSucc_3 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro hvImpl
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hvImpl
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 mulSumProdUnivTwo).2.2 (((hPs P).1 hP).2.2 mulSumProdUnivTwo hbq)
    · rintro ⟨hvImpl, polynomialAeval_26⟩
      obtain ⟨integralClosureAdjoin, P, hPp, hP0, realInProof_31, hc⟩ := integralClosureIff t ht hfd _ hq v hvImpl polynomialAeval_26
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, realInProof_31⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine vEqW_11 t ht hfd (V P) v (hV P hP).1 hvImpl
        (fun b => ((hV P hP).2.1 b).1) integralClosureAdjoin ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [oneIdentity_210 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP mulSumProdUnivTwo hbq
      have k1Impl := ((hV P hP).2.2 mulSumProdUnivTwo hb0Impl (e P)).1 h1
      have k2Impl : ¬ ((e P + 1 : ℕ) : ℤ) ≤ primrecSucc (V P mulSumProdUnivTwo) := fun h =>
        h2 (((hV P hP).2.2 mulSumProdUnivTwo hb0Impl (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' hVV
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, hVV]

theorem oneIdentity_414 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem primrecSuccIff_20 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ < 1 ↔ 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem algebraMapEqOne_18 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  oneIdentity_414 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (hvImpl.1 _) (hvImpl.2 c)

theorem aevalLeDegreeOf (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def mvPolynomialPolynomial_31 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem polynomialIdentity_152 : mvPolynomialPolynomial_31 (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [mvPolynomialPolynomial_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem polynomialIdentity_153 : mvPolynomialPolynomial_31 (X 1) = Polynomial.X := by
  simp only [mvPolynomialPolynomial_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem natDegreeEqDegreeOf_2 (P : MvPolynomial (Fin 2) ℂ) :
    (mvPolynomialPolynomial_31 P).natDegree = degreeOf 1 P := by
  simp only [mvPolynomialPolynomial_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem coeffEqPolynomial_8 (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (mvPolynomialPolynomial_31 P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [mvPolynomialPolynomial_31, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem polynomialEqAeval_24 {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (mvPolynomialPolynomial_31 Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (mvPolynomialPolynomial_31 : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := mvPolynomialPolynomial_31.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [polynomialIdentity_152]
      · simp [polynomialIdentity_153]
  exact RingHom.congr_fun this Q

theorem finrankEqTotalDegree_2 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have hMinpolyIdentity_2 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ aevalLeDegreeOf Φ)
  set Ψ := mvPolynomialPolynomial_31 Φ with hΨ
  have hDegreeEqBy : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, natDegreeEqDegreeOf_2, hMinpolyIdentity_2]
  obtain ⟨c, hc⟩ := coeffEqPolynomial_8 Φ hMinpolyIdentity_2.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, hDegreeEqBy, ← hMinpolyIdentity_2]; exact hc
  have hIrreducibleEqMulEquiv_3 : Irreducible Ψ := (MulEquiv.irreducible_iff mvPolynomialPolynomial_31).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply hIrreducibleEqMulEquiv_3.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set polynomialInProof_126 := Polynomial.C (Polynomial.C c⁻¹) * Ψ with monotoneInProof_93
  have hmonImpl : polynomialInProof_126.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have hIrreducibleEqIrreducibleIsUnitMul : Irreducible polynomialInProof_126 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 hIrreducibleEqMulEquiv_3
  have hG : Irreducible (polynomialInProof_126.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (hmonImpl.irreducible_iff_irreducible_map_fraction_map).1 hIrreducibleEqIrreducibleIsUnitMul
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (polynomialInProof_126.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have hMonicEqMonicProdOfMonic : P.Monic := (hmonImpl.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(hmonImpl.map _).natDegree_map, hmonImpl.natDegree_map, monotoneInProof_93,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), hDegreeEqBy]
  have hAlgebraicNumbersDivisibility : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, monotoneInProof_93,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, polynomialEqAeval_24, h0, mul_zero]
  have hminImpl : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr hAlgebraicNumbersDivisibility hMonicEqMonicProdOfMonic
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, hMonicEqMonicProdOfMonic, hAlgebraicNumbersDivisibility⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hminImpl,
    hPdeg]

theorem polynomialEqTotalDegree_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ primrecSucc (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, mvPowerSeriesConstantCoeff_4, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    finrankEqTotalDegree_2 Φ hP.vanishingIdealEqIdeal.1 (hP.inf _ rfl).1 x y hx hxy mvPowerSeriesConstantCoeff_4
  set subalgebraMatrixGt := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x subalgebraMatrixGt := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : subalgebraMatrixGt.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have rEqZero : subalgebraMatrixGt ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : subalgebraMatrixGt.roots.Nodup := Polynomial.nodup_roots hsep
  set S := subalgebraMatrixGt.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have hprodImpl : subalgebraMatrixGt = Polynomial.C subalgebraMatrixGt.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := subalgebraMatrixGt) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, PlaceImpl ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v hvImpl
    rw [hfx, hprodImpl, map_mul, Polynomial.aeval_C, map_mul,
      algebraMapEqOne_18 v hvImpl _ (Polynomial.leadingCoeff_ne_zero.2 rEqZero), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (primrecSucc (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (finiteDimensionalEqFinrank_7 hL x hx a).2
  choose SubringEtaleLamEtaleRegData hPowEqLeTrans_14 using hA
  have honeImpl : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, PlaceImpl ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v hvImpl h
    have hc := algebraMapEqOne_18 v hvImpl (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have hPolynomialEqAlgebraMap : ∀ a ∈ S, ∀ v ∈ SubringEtaleLamEtaleRegData a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v hvImpl
    obtain ⟨hNMembership, hva⟩ := ((hPowEqLeTrans_14 a).1 v).1 hvImpl
    rw [hfv v hNMembership.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact honeImpl a b (Finset.ne_of_mem_erase hb).symm v hNMembership.1 hva
  have hmem : ∀ v, v ∈ S.biUnion SubringEtaleLamEtaleRegData ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hvImpl⟩
      refine ⟨(((hPowEqLeTrans_14 a).1 v).1 hvImpl).1, ?_⟩
      rw [hPolynomialEqAlgebraMap a ha v hvImpl]
      exact (((hPowEqLeTrans_14 a).1 v).1 hvImpl).2
    · rintro ⟨hNMembership, hlt⟩
      rw [hfv v hNMembership.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((hPowEqLeTrans_14 a).1 v).2 ⟨hNMembership, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint SubringEtaleLamEtaleRegData := by
    intro a _ b _ hNeInProof
    refine Finset.disjoint_left.2 fun v hvImpl hv' => ?_
    obtain ⟨hNMembership, hva⟩ := ((hPowEqLeTrans_14 a).1 v).1 hvImpl
    exact (((hPowEqLeTrans_14 b).1 v).1 hv').2.ne (honeImpl a b hNeInProof v hNMembership.1 hva)
  refine ⟨S.biUnion SubringEtaleLamEtaleRegData, hmem, fun v hvImpl => ?_, ?_⟩
  · obtain ⟨hNMembership, hlt⟩ := (hmem v).1 hvImpl
    have hNeInProof : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨subalgebraMatrixGt, rEqZero, h⟩
    have := (primrecSuccIff_20 _ hNeInProof (hNMembership.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ SubringEtaleLamEtaleRegData a, (primrecSucc (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (hPowEqLeTrans_14 a).2]
      exact Finset.sum_congr rfl fun v hvImpl => by rw [hPolynomialEqAlgebraMap a ha v hvImpl]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def multiplicativeOfAdd_3 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccIdentity_222 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ = multiplicativeOfAdd_3 (primrecSucc γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold logLeNatAbs at hl
  unfold primrecSucc multiplicativeOfAdd_3
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem iffUnfoldWithZero_7 (a b : ℤ) : multiplicativeOfAdd_3 a ≤ multiplicativeOfAdd_3 b ↔ b ≤ a := by
  unfold multiplicativeOfAdd_3
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem mulEqAdd_168 (a b : ℤ) :
    multiplicativeOfAdd_3 a * multiplicativeOfAdd_3 b = multiplicativeOfAdd_3 (a + b) := by
  unfold multiplicativeOfAdd_3
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem oneIdentity_262 : multiplicativeOfAdd_3 0 = 1 := by
  unfold multiplicativeOfAdd_3
  simp
  rfl

theorem powIdentity_1207 (k : ℕ) : multiplicativeOfAdd_3 1 ^ k = multiplicativeOfAdd_3 k := by
  induction k with
  | zero => simp [oneIdentity_262]
  | succ k ih => rw [pow_succ, ih, mulEqAdd_168]; push_cast; rfl

theorem primrecSuccIdentity_71 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (x : L) (hx : x ≠ 0) : v x = multiplicativeOfAdd_3 (primrecSucc (v x)) :=
  primrecSuccIdentity_222 _ ((Valuation.ne_zero_iff v).mpr hx) (hvImpl.1 x)

theorem algebraMapEqOne_38 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [primrecSuccIdentity_71 v hvImpl _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), hvImpl.2 c, oneIdentity_262]

theorem algebraMapLeOne_30 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [algebraMapEqOne_38 v hvImpl c hc]

theorem primrecSuccNe {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (π : L) (hπ : primrecSucc (v π) = 1) : π ≠ 0 ∧ v π = multiplicativeOfAdd_3 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  exact ⟨h0, by rw [primrecSuccIdentity_71 v hvImpl π h0, hπ]⟩

theorem oneIdentityNotLeLe {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (π : L) (hπ : primrecSucc (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = multiplicativeOfAdd_3 n := ⟨_, primrecSuccIdentity_71 v hvImpl x h0⟩
  rw [(primrecSuccNe v hvImpl π hπ).2, hn, iffUnfoldWithZero_7]
  rw [hn, ← oneIdentity_262] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((iffUnfoldWithZero_7 _ _).mpr h)
  omega

theorem powBoundInProof_1121 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v)
    (π : L) (hπ : primrecSucc (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = multiplicativeOfAdd_3 n := ⟨_, primrecSuccIdentity_71 v hvImpl x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(primrecSuccNe v hvImpl π hπ).2, powIdentity_1207, hn, iffUnfoldWithZero_7]
  omega

theorem powBoundInProof_1438 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (π : L) (hπ : primrecSucc (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(primrecSuccNe v hvImpl π hπ).2, powIdentity_1207, powIdentity_1207, iffUnfoldWithZero_7]
  exact_mod_cast hab

theorem oneStrictBound_59 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (π : L) (hπ : primrecSucc (v π) = 1) : v π < 1 := by
  rw [(primrecSuccNe v hvImpl π hπ).2, ← oneIdentity_262]
  refine lt_of_le_of_ne ((iffUnfoldWithZero_7 _ _).mpr (by norm_num)) (fun e => ?_)
  have := (iffUnfoldWithZero_7 0 1).mp e.ge
  omega

def subalgebraInProof_230 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := algebraMapLeOne_30 v hvImpl c

theorem polynomialLeOne_15 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : subalgebraInProof_230 v hvImpl) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : subalgebraInProof_230 v hvImpl) g : subalgebraInProof_230 v hvImpl) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (subalgebraInProof_230 v hvImpl).val _ g).symm
  rw [← e]
  exact h

def polynomialInProof_92 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem polynomialIdentity_159 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    polynomialInProof_92 p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [polynomialInProof_92]

theorem polynomialIdentity_148 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (polynomialInProof_92 p0 y P) = polynomialInProof_92 (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem polynomialLeOne_4 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (polynomialInProof_92 x y P) ≤ 1 := by
  have h := (polynomialInProof_92 (⟨x, hx⟩ : subalgebraInProof_230 v hvImpl) ⟨y, hy⟩ P).2
  have e := polynomialIdentity_148 (subalgebraInProof_230 v hvImpl).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : polynomialInProof_92 x y P =
      ((polynomialInProof_92 (⟨x, hx⟩ : subalgebraInProof_230 v hvImpl) ⟨y, hy⟩ P : subalgebraInProof_230 v hvImpl) : L) :=
    e.symm
  rw [e2]
  exact h

theorem polynomialLeSub_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (polynomialInProof_92 p0 x P - polynomialInProof_92 p0 y P) ≤ v (x - y) := by
  set O := subalgebraInProof_230 v hvImpl
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, polynomialInProof_92 p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := polynomialIdentity_148 O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem polynomialLePow_8 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (π : L) (hπ : primrecSucc (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨hValueNeZero, -⟩ := primrecSuccNe v hvImpl π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hValueNeZero)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := oneIdentityNotLeLe v hvImpl π hπ _ hg
    have hSpanEqSumMem : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, hSpanEqSumMem, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, hSpanEqSumMem]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem polynomialBound_65 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hvImpl : PlaceImpl ℂ v) (π : L) (hπ : primrecSucc (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨hValueNeZero, -⟩ := primrecSuccNe v hvImpl π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hValueNeZero)
  have hϖ := oneStrictBound_59 v hvImpl π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => polynomialLeOne_15 v hvImpl π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have hdec := Polynomial.X_mul_divX_add G
    have logHeightLeFinrank : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← hdec]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hderImpl : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← hdec]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have hRingHomIdentity_6 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using powBoundInProof_1438 v hvImpl π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [logHeightLeFinrank]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans hRingHomIdentity_6) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [algebraMapEqOne_38 v hvImpl _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [logHeightLeFinrank, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [hderImpl, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem derivationEqPolynomial_3 (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (polynomialInProof_92 p0 y P) = polynomialInProof_92 p0 y P' * δ p0 +
        polynomialInProof_92 p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [polynomialInProof_92, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem polynomialDistinct_12 {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨colIdentityMemValuationSubring, s1, hs1, e1⟩ := hp
    obtain ⟨BinaryPolynomialImpl, s2, hs2Impl, e2⟩ := hq
    refine ⟨Polynomial.C s2 * colIdentityMemValuationSubring + Polynomial.C s1 * BinaryPolynomialImpl, s1 * s2, by simp [hs1, hs2Impl], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem polynomialIdentity_134 {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), polynomialInProof_92 π u P = 0 ∧
      polynomialInProof_92 π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ polynomialInProof_92 π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := polynomialDistinct_12 π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : polynomialInProof_92 π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [polynomialInProof_92, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, hAsIdealIff, hSumMemRange⟩ := Nat.find_spec hex
  refine ⟨P, hAsIdealIff, fun hd => ?_⟩
  have hn0Impl : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, polynomialIdentity_159] at hAsIdealIff
    apply hπ
    refine ⟨P.coeff 0, ?_, hAsIdealIff⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hd0Impl : Polynomial.derivative P ≠ 0 :=
    fun h => hn0Impl (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← hSumMemRange]
    exact Polynomial.natDegree_derivative_lt hn0Impl
  exact Nat.find_min hex hlt ⟨_, hd0Impl, hd, rfl⟩

theorem placeLeOfLtLe {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (hvImpl : PlacePrimrecSuccCondition_4 v) (π : L) (hπ : primrecSucc (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have hplImpl : PlaceImpl ℂ v := hvImpl.1
  have hϖ := oneStrictBound_59 v hplImpl π hπ
  have primrecSuccPolynomial : v π ≤ 1 := le_of_lt hϖ
  have hValuationBound_3 : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := hplImpl.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (finiteDimensionalEqFinrank_7 hL π hValuationBound_3 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    algebraMapLtOne_2 v (fun c hc => algebraMapEqOne_38 v hplImpl c hc) hValuationBound_3 hϖ hw
  obtain ⟨P, hP0, hNatDegreeLeN⟩ := polynomialIdentity_134 π hValuationBound_3 hfin u
  obtain ⟨c, hc⟩ := powBoundInProof_1121 v hplImpl π hπ _ hNatDegreeLeN
  obtain ⟨U, hU⟩ := polynomialLePow_8 v hplImpl π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := derivationEqPolynomial_3 P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have hUe : v (Polynomial.aeval π U) ≤ 1 := polynomialLeOne_15 v hplImpl π primrecSuccPolynomial U
  have hPolynomialIdentity_55 : ∀ R, Polynomial.aeval π (polynomialInProof_92 Polynomial.X U R) =
      polynomialInProof_92 π (Polynomial.aeval π U) R := by
    intro R
    have := polynomialIdentity_148 (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (polynomialInProof_92 Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [hPolynomialIdentity_55, ← sub_zero (polynomialInProof_92 π (Polynomial.aeval π U) P), ← hP0]
    refine (polynomialLeSub_2 v hplImpl π _ u primrecSuccPolynomial hUe hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have hMvPolynomialIdentity_8 := polynomialBound_65 v hplImpl π hπ c _ hQ
  rw [hBc, map_add, map_mul, hPolynomialIdentity_55, hPolynomialIdentity_55] at hMvPolynomialIdentity_8
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    polynomialLeOne_15 v hplImpl π primrecSuccPolynomial _
  have ha := polynomialLeSub_2 v hplImpl π u _ primrecSuccPolynomial hu hUe P'
  have hb := polynomialLeSub_2 v hplImpl π u _ primrecSuccPolynomial hu hUe (Polynomial.derivative P)
  have hpowImpl : v π ^ (c + 1) ≤ v π ^ c := powBoundInProof_1438 v hplImpl π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := polynomialInProof_92 π u P'
  set b := polynomialInProof_92 π u (Polynomial.derivative P)
  set a' := polynomialInProof_92 π (Polynomial.aeval π U) P'
  set b' := polynomialInProof_92 π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) hMvPolynomialIdentity_8)
    · exact (ha.trans hU).trans hpowImpl
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans hpowImpl)
  have hb0Impl : b ≠ 0 := hNatDegreeLeN
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have hkeyImpl : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ hb0Impl
    linear_combination (-1 : L) * hLc + D π * e1
  rw [hkeyImpl, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hb0Impl)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem oneIdentity_459 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [logLeNatAbs] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [primrecSucc] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem algebraMapLeOne_33 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlacePrimrecSuccCondition_4 v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [oneIdentity_459 _ h0 (hvImpl.1.1 _) (hvImpl.1.2 c)]

theorem ratFuncEqOne_5 (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem oneIdentity_369 {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := ratFuncEqOne_5 ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have hAlgebraMapEqMapAlgebraMap_2 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have hIntermediateFieldIdentity_20 : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, hAlgebraMapEqMapAlgebraMap_2, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, hIntermediateFieldIdentity_20, map_one]

theorem valueEqZero_1438 {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem valueEqZero_914 {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := valueEqZero_1438 x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem primrecSuccEqLiftKaehler {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ regularDifferentials ℂ L, ∀ v : Valuation L Γ, PlacePrimrecSuccCondition_4 v → ∀ π : L, primrecSucc (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (finiteDimensionalEqFinrank_7 hL x hx 0).1
  refine ⟨oneIdentity_369 x hx, fun E hE => ?_⟩
  have hValuationEqOne : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := valueEqZero_914 x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have hidImpl : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [hValuationEqOne u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) hidImpl
    simpa using this
  intro ω hω v hvImpl π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (algebraMapLeOne_33 v hvImpl c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (placeLeOfLtLe hL v hvImpl π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (algebraMapLeOne_33 v hvImpl a)).trans hb

theorem oneIdentity_405 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem oneStrictBound_82 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem algebraMapEqOne_13 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlacePrimrecSuccCondition_4 v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine oneIdentity_405 ?_ (hvImpl.1.1 _) (hvImpl.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem algebraMapLeOne_46 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlacePrimrecSuccCondition_4 v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (algebraMapEqOne_13 hvImpl c hc).le

theorem algebraMapLtOne_59 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hvImpl : PlacePrimrecSuccCondition_4 v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := hvImpl.2
  have primrecSuccPolynomial : v π < 1 := oneStrictBound_82 (hvImpl.1.1 π) hπ
  have htrImpl : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := hvImpl.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (finiteDimensionalEqFinrank_7 hL π htrImpl 0).1
  exact algebraMapLtOne_2 v (fun c hc => algebraMapEqOne_13 hvImpl c hc) htrImpl primrecSuccPolynomial hz

theorem mvPolynomialIff_34 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (hvImpl : PlacePrimrecSuccCondition_4 v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 y0Impl : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, y0Impl] P = 0 := by
  obtain ⟨x0, hx0⟩ := algebraMapLtOne_59 hL hvImpl x hx
  obtain ⟨y0Impl, hy0⟩ := algebraMapLtOne_59 hL hvImpl y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have hzzImpl : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, y0Impl] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] p) *
              (![x, y] i - algebraMap ℂ L (![x0, y0Impl] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, y0Impl] i)) :=
              mul_le_mul' (algebraMapLeOne_46 hvImpl _) le_rfl
          _ < 1 := by rw [one_mul]; exact hzzImpl i
  refine ⟨x0, y0Impl, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra hNeInProof
    have e1 := algebraMapEqOne_13 hvImpl _ hNeInProof
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, y0Impl] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def multiplicativeOfAdd_9 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccEqK (k : ℤ) : primrecSucc (multiplicativeOfAdd_9 k) = k := by
  unfold primrecSucc multiplicativeOfAdd_9
  simp

theorem iffUnfoldWithZero_9 (k l : ℤ) : multiplicativeOfAdd_9 k < multiplicativeOfAdd_9 l ↔ l < k := by
  unfold multiplicativeOfAdd_9
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem addEqMul_90 (k l : ℤ) :
    multiplicativeOfAdd_9 (k + l) = multiplicativeOfAdd_9 k * multiplicativeOfAdd_9 l := by
  unfold multiplicativeOfAdd_9
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem primrecSuccIdentity_90 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : v a = multiplicativeOfAdd_9 (primrecSucc (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := hvImpl.1 a
  rw [← hz] at hlg ⊢
  unfold logLeNatAbs at hlg
  unfold primrecSucc multiplicativeOfAdd_9
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem primrecSuccIdentity_54 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (v (a * b)) = primrecSucc (v a) + primrecSucc (v b) := by
  rw [map_mul, primrecSuccIdentity_90 hvImpl ha, primrecSuccIdentity_90 hvImpl hb, ← addEqMul_90]
  simp only [primrecSuccEqK]

theorem primrecSuccIff_17 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ primrecSucc (v b) < primrecSucc (v a) := by
  rw [primrecSuccIdentity_90 hvImpl ha, primrecSuccIdentity_90 hvImpl hb, iffUnfoldWithZero_9, primrecSuccEqK,
    primrecSuccEqK]

theorem primrecSuccIff_32 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ primrecSucc (v b) ≤ primrecSucc (v a) := by
  rw [← not_lt, ← not_lt, primrecSuccIff_17 hvImpl hb ha]

theorem primrecSuccIff_70 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ primrecSucc (v a) = primrecSucc (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [primrecSuccIdentity_90 hvImpl ha, primrecSuccIdentity_90 hvImpl hb, h]

theorem primrecSuccEqZero_79 : primrecSucc (1 : Γ) = 0 := by
  have : (1 : Γ) = multiplicativeOfAdd_9 0 := by
    unfold multiplicativeOfAdd_9
    simp
    rfl
  rw [this, primrecSuccEqK]

theorem primrecSuccIff_5 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < primrecSucc (v a) := by
  have h := primrecSuccIff_17 hvImpl ha one_ne_zero
  rwa [map_one, primrecSuccEqZero_79] at h

theorem primrecSuccIff_45 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ primrecSucc (v a) := by
  have h := primrecSuccIff_32 hvImpl ha one_ne_zero
  rwa [map_one, primrecSuccEqZero_79] at h

theorem primrecSuccIff_21 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ primrecSucc (v a) = 0 := by
  have h := primrecSuccIff_70 hvImpl ha one_ne_zero
  rwa [map_one, primrecSuccEqZero_79] at h

theorem primrecSuccIdentity_137 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : primrecSucc (v (a ^ n)) = n * primrecSucc (v a) := by
  induction n with
  | zero => simp [primrecSuccEqZero_79]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_54 hvImpl (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccIdentity_204 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : primrecSucc (v a⁻¹) = - primrecSucc (v a) := by
  have h := primrecSuccIdentity_54 hvImpl ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, primrecSuccEqZero_79] at h
  omega

theorem algebraMapEqOne_62 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [primrecSuccIff_21 hvImpl ((map_ne_zero _).mpr hc)]
  exact hvImpl.2 c

theorem algebraMapLeOne_36 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_62 hvImpl hc).le

theorem primrecSuccDistinct_2 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hvImpl : PlacePrimrecSuccCondition_4 v) {π : L} (hπ : primrecSucc (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ primrecSucc (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ primrecSucc (v (D g)) = primrecSucc (v g) - 1 + primrecSucc (v (D π))) := by
  have hp := hvImpl.1
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, primrecSucc (v g) = (m : ℤ) + 1 := ⟨(primrecSucc (v g) - 1).toNat, by omega⟩
  have hIsLocalRingIdentity_2 : π ^ m ≠ 0 := pow_ne_zero _ hValueNeZero
  have hPowNePowNeZero_14 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ hValueNeZero
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg hPowNePowNeZero_14
  have hEvalEqZero : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have hPrimrecSuccIdentity_7 : primrecSucc (v w) = 0 := by
    have := primrecSuccIdentity_54 hp hPowNePowNeZero_14 hw0
    rw [← hEvalEqZero, primrecSuccIdentity_137 hp hValueNeZero, hπ] at this
    push_cast at this
    omega
  have hValuationEqBy_2 : v w ≤ 1 := (primrecSuccIff_45 hp hw0).mpr hPrimrecSuccIdentity_7.ge
  have hC := placeLeOfLtLe hL v hvImpl π hπ D w hValuationEqBy_2
  have hCastSuccIdentity : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [hEvalEqZero, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [hCastSuccIdentity, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have coefficientNormInProof : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 hIsLocalRingIdentity_2) hw0) h0
    have hPrimrecSuccIdentity_19 : primrecSucc (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := algebraMapEqOne_62 hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, primrecSuccEqZero_79]
    have hPrimrecSuccIdentity_42 : primrecSucc (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + primrecSucc (v (D π)) := by
      rw [primrecSuccIdentity_54 hp (mul_ne_zero (mul_ne_zero hn1 hIsLocalRingIdentity_2) hw0) h0,
        primrecSuccIdentity_54 hp (mul_ne_zero hn1 hIsLocalRingIdentity_2) hw0, primrecSuccIdentity_54 hp hn1 hIsLocalRingIdentity_2,
        primrecSuccIdentity_137 hp hValueNeZero, hπ, hPrimrecSuccIdentity_7, hPrimrecSuccIdentity_19]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases hDw : D w = 0
      · rw [hDw, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr coefficientNormInProof
      · rw [primrecSuccIff_17 hp (mul_ne_zero hPowNePowNeZero_14 hDw) coefficientNormInProof, hPrimrecSuccIdentity_42,
          primrecSuccIdentity_54 hp hPowNePowNeZero_14 hDw, primrecSuccIdentity_137 hp hValueNeZero, hπ]
        have := (primrecSuccIff_32 hp hDw h0).mp hC
        push_cast
        linarith
    have hvalImpl : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [hCastSuccIdentity]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have hAlgebraMapDistinct_14 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at hvalImpl
      exact coefficientNormInProof ((Valuation.zero_iff v).mp hvalImpl.symm)
    refine ⟨hAlgebraMapDistinct_14, ?_⟩
    rw [(primrecSuccIff_70 hp hAlgebraMapDistinct_14 coefficientNormInProof).mp hvalImpl, hPrimrecSuccIdentity_42, hm']
    ring

def subalgebraInProof_214 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := algebraMapLeOne_36 hvImpl c

theorem polynomialLeOne_16 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ subalgebraInProof_214 hvImpl :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem polynomialEqOne_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (hptImpl : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_16 hvImpl a ht)) hptImpl
  have hb := polynomialLeOne_16 hvImpl b ht
  have hd := polynomialLeOne_16 hvImpl (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) hNeInProof
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem aevalIdentity_678 {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem aevalMemAdjoin_13 {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem primrecSuccIdentity_80 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hvImpl : PlacePrimrecSuccCondition_4 v) {π : L} (hπ : primrecSucc (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (polynomialEval_19 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (subalgebraInProof_4 : Derivation ℂ L L) (hE0 : subalgebraInProof_4 a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (hq0Impl : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    primrecSucc (v (Polynomial.aeval a q)) = 1 ∧ subalgebraInProof_4 π ≠ 0 ∧ primrecSucc (v (subalgebraInProof_4 π)) = 0 := by
  have hp := hvImpl.1
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have hConstantCoeffEqZero : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at polynomialEval_19
    exact zero_ne_one polynomialEval_19
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have hValueEqZero_16 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ subalgebraInProof_214 hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • subalgebraInProof_4 with hD
  have hDapp : ∀ g, D g = φ * subalgebraInProof_4 g := fun g => rfl
  have hEb : φ * subalgebraInProof_4 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := aevalIdentity_678 subalgebraInProof_4 a b G
    rw [hG, map_zero, hE0] at h
    linear_combination -h
  have hRMembership : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [hDapp, hE0, mul_one]
        exact aevalMemAdjoin_13 _ _ _
      · rw [hDapp, hEb]
        exact neg_mem (aevalMemAdjoin_13 _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have normAddLe : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have hDt : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [hDapp, ht, Derivation.map_aeval, hE0, smul_eq_mul, mul_one]
  have hq' := polynomialEqOne_3 hp hq ha hqa
  have hMapMulIdentity_5 : v (D t) = 1 := by rw [hDt, map_mul, polynomialEval_19, hq', one_mul]
  have hSumNonnegIdentity_2 : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at hMapMulIdentity_5
    exact zero_ne_one hMapMulIdentity_5
  have hPrimrecSuccIdentity_51 : primrecSucc (v (D t)) = 0 := (primrecSuccIff_21 hp hSumNonnegIdentity_2).mp hMapMulIdentity_5
  have he : 1 ≤ primrecSucc (v t) := (primrecSuccIff_5 hp hq0Impl).mp hqa
  obtain ⟨hz, hnz⟩ := primrecSuccDistinct_2 hL hvImpl hπ D hq0Impl he
  have integerInProof_25 : D π ≠ 0 := fun h => hSumNonnegIdentity_2 (hz h)
  have hPrimrecSuccIdentity_33 : primrecSucc (v (D π)) = 1 - primrecSucc (v t) := by
    have := (hnz integerInProof_25).2
    omega
  have hdivImpl : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → primrecSucc (v A) = n → primrecSucc (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA hA0Impl hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := primrecSuccDistinct_2 hL hvImpl hπ D hA0Impl (by omega)
        obtain ⟨hSymbol_2, hMultiplicative_22⟩ := h2 integerInProof_25
        have hMultiplicative_6 := hRMembership A hA
        have hgeImpl : 0 ≤ primrecSucc (v (D A)) := (primrecSuccIff_45 hp hSymbol_2).mp (hValueEqZero_16 _ hMultiplicative_6)
        rw [hMultiplicative_22, hAn, hPrimrecSuccIdentity_33] at hgeImpl
        obtain ⟨k, hk1Impl, hk2Impl⟩ : ∃ k : ℕ, (k : ℤ) = n - primrecSucc (v t) ∧ k < n :=
          ⟨(n - primrecSucc (v t)).toNat, by omega, by omega⟩
        have h3 := ih k hk2Impl (D A) hMultiplicative_6 hSymbol_2 (by rw [hMultiplicative_22, hAn, hPrimrecSuccIdentity_33, hk1Impl]; ring)
        have h4 := dvd_add h3 (dvd_refl (primrecSucc (v t)))
        rwa [hk1Impl, sub_add_cancel] at h4
  have hAlgebraicNumbersEqIntermediate : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp hAlgebraicNumbersEqIntermediate
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hValueNeZero hAB
  have hA0Impl : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hValueNeZero hAB
  have hPrimrecSuccIdentity_13 : primrecSucc (v π) = primrecSucc (v A) - primrecSucc (v B) := by
    rw [hAB, div_eq_mul_inv, primrecSuccIdentity_54 hp hA0Impl (inv_ne_zero hB0),
      primrecSuccIdentity_204 hp hB0]
    ring
  have hA1 := (primrecSuccIff_45 hp hA0Impl).mp (hValueEqZero_16 A hA)
  have hB1 := (primrecSuccIff_45 hp hB0).mp (hValueEqZero_16 B hB)
  have gam_3 := hdivImpl (primrecSucc (v A)).toNat A hA hA0Impl (Int.toNat_of_nonneg hA1).symm
  have hBd := hdivImpl (primrecSucc (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at gam_3
  rw [Int.toNat_of_nonneg hB1] at hBd
  have he1 : primrecSucc (v t) ∣ 1 := by
    rw [← hπ, hPrimrecSuccIdentity_13]
    exact dvd_sub gam_3 hBd
  have hte : primrecSucc (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have hSubalgebraDistinct_3 : subalgebraInProof_4 π ≠ 0 := by
    intro h
    apply integerInProof_25
    rw [hDapp, h, mul_zero]
  refine ⟨hte, hSubalgebraDistinct_3, ?_⟩
  have h5 := primrecSuccIdentity_54 hp hConstantCoeffEqZero hSubalgebraDistinct_3
  rw [← hDapp, hPrimrecSuccIdentity_33, hte, (primrecSuccIff_21 hp hConstantCoeffEqZero).mp polynomialEval_19] at h5
  omega

theorem aevalLeOne_13 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ subalgebraInProof_214 hvImpl := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (aevalMemAdjoin_13 a b P)

theorem aevalEqPolynomial_23 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem aevalEqPolynomial_12 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem oneLePolynomial {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : primrecSucc (v t) < 0 := by
    have h3 := (primrecSuccIff_17 hvImpl one_ne_zero ht0Impl).mp (by rwa [map_one])
    rwa [map_one, primrecSuccEqZero_79] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hcnImpl : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ ht0Impl
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, algebraMapEqOne_62 hvImpl hcnImpl, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (algebraMapLeOne_36 hvImpl _)
    · rw [primrecSuccIff_17 hvImpl (pow_ne_zero _ ht0Impl) hT, primrecSuccIdentity_137 hvImpl ht0Impl,
        primrecSuccIdentity_137 hvImpl ht0Impl]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    primrecSuccIff_32 hvImpl one_ne_zero hT, map_one, primrecSuccEqZero_79, primrecSuccIdentity_137 hvImpl ht0Impl]
  nlinarith


theorem mvPolynomialEqPolynomial_24 (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← aevalEqPolynomial_23 a b p]
  rfl

theorem aevalEqSupport_21 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem addLeTotalDegree_9 (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def polynomialInProof_74 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem polynomialEqSupport_7 (Φ : MvPolynomial (Fin 2) ℂ) :
    polynomialInProof_74 Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold polynomialInProof_74
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem coeffNeZero_34 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (hdegImpl : (polynomialInProof_74 Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (polynomialInProof_74 Φ).coeff Φ.totalDegree = 0 := by
    rw [polynomialEqSupport_7, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : polynomialInProof_74 Φ = 0 := by
    by_contra hNeInProof
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr hNeInProof
    rw [Polynomial.leadingCoeff, hdegImpl, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← hdegImpl, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem notTotalDegreeFinsupp {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with hmsImpl
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [aevalEqSupport_21, ← Finset.add_sum_erase _ _ hms] at h
  have hAlgebraMapLeT : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have hPrimrecSuccIdentity_18 : primrecSucc (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [algebraMapEqOne_62 hvImpl hc, primrecSuccEqZero_79]
  have htermImpl : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : primrecSucc (v y) < 0 := by
    have h3 := (primrecSuccIff_17 hvImpl one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, primrecSuccEqZero_79] at h3
  have hXY : primrecSucc (v y) < primrecSucc (v x) := (primrecSuccIff_17 hvImpl hx hy).mp h2
  have hT0Impl : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero hAlgebraMapLeT (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT0Impl)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hNeInProof := Finset.ne_of_mem_erase hm
    have hdegImpl := addLeTotalDegree_9 Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (algebraMapLeOne_36 hvImpl _)
    · rw [primrecSuccIff_17 hvImpl hxy0 hT0Impl, primrecSuccIdentity_54 hvImpl hAlgebraMapLeT (pow_ne_zero _ hy),
        primrecSuccIdentity_54 hvImpl (pow_ne_zero _ hx) (pow_ne_zero _ hy), primrecSuccIdentity_137 hvImpl hx,
        primrecSuccIdentity_137 hvImpl hy, primrecSuccIdentity_137 hvImpl hy, hPrimrecSuccIdentity_18]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply hNeInProof
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have h6Impl : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos h6Impl hY.le]
  rw [htermImpl] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact hT0Impl ((Valuation.zero_iff v).mp h3.symm)

theorem polynomialEqZero_29 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (polynomialInProof_74 Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have coeffInProof_52 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← aevalEqSupport_21, h, mul_zero]
  rw [← coeffInProof_52, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), polynomialEqSupport_7,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have hdegImpl := addLeTotalDegree_9 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem castRingHomEqPolynomial_2 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem primrecSuccIdentity_70 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (hvImpl : PlacePrimrecSuccCondition_4 v) (π : L) (hπ : primrecSucc (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → primrecSucc (v (E π)) = 1 - primrecSucc (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → primrecSucc (v (E π)) = 0) ∧
    (1 < v x → primrecSucc (v x) = -1 ∧ primrecSucc (v (E π)) = 2) := by
  obtain ⟨hL, hxTImpl, hxy, hΦ, -⟩ := hP.field
  have hp := hvImpl.1
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  obtain ⟨hdegImpl, hsep, -⟩ := hP.inf (polynomialInProof_74 Φ) rfl
  have hcoefImpl := coeffNeZero_34 Φ hP.vanishingIdealEqIdeal.1 hdegImpl
  obtain ⟨hSeparableEqBy, hfx⟩ := castRingHomEqPolynomial_2 (L := L) f hP.cover.1.1
  set algebraMapIdentity_5 := f.map (Int.castRingHom ℂ) with hfq
  have hPolynomialDistinct_13 : algebraMapIdentity_5 ≠ 0 := hSeparableEqBy.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxTImpl isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hLamIdentity_2 : v x ≤ 1 := by
      by_contra hgt
      have h1 := oneLePolynomial hp hPolynomialDistinct_13 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := polynomialEqOne_3 hp hSeparableEqBy hLamIdentity_2 hlt
    have hPolynomialDistinct_17 : Polynomial.aeval x algebraMapIdentity_5 ≠ 0 := fun h => hxTImpl ⟨algebraMapIdentity_5, hPolynomialDistinct_13, h⟩
    have he := (primrecSuccIff_5 hp hPolynomialDistinct_17).mp hlt
    obtain ⟨hz, hnz⟩ := primrecSuccDistinct_2 hL hvImpl hπ E hPolynomialDistinct_17 he
    have algebraMapInProof_166 : E (Polynomial.aeval x algebraMapIdentity_5) = Polynomial.aeval x (Polynomial.derivative algebraMapIdentity_5) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have hPolynomialDistinct_9 : E (Polynomial.aeval x algebraMapIdentity_5) ≠ 0 := by
      rw [algebraMapInProof_166]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have hMultiplicative_8 : E π ≠ 0 := fun h => hPolynomialDistinct_9 (hz h)
    have h1 := (hnz hMultiplicative_8).2
    rw [(primrecSuccIff_21 hp hPolynomialDistinct_9).mp (by rw [algebraMapInProof_166]; exact hu)] at h1
    omega
  · intro hLamIdentity_2 hf1
    have hMaxBound_3 : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact notTotalDegreeFinsupp hp Φ hcoefImpl hΦ hx0 ⟨hgt, lt_of_le_of_lt hLamIdentity_2 hgt⟩
    obtain ⟨x0, y0Impl, hEImpl⟩ := mvPolynomialIff_34 hL v hvImpl x y hLamIdentity_2 hMaxBound_3
    have mvPowerSeriesConstantCoeff_4 : MvPolynomial.eval ![x0, y0Impl] Φ = 0 :=
      (hEImpl Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have rEqZero : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (hEImpl (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) algebraMapIdentity_5)).mpr (by
        rw [mvPolynomialEqPolynomial_24, (castRingHomEqPolynomial_2 (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [aevalEqPolynomial_23, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, y0Impl] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact rEqZero (hP.cover.2 x0 y0Impl mvPowerSeriesConstantCoeff_4 (Or.inl h0))
    have polynomialEval_19 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (aevalLeOne_13 hp _ hLamIdentity_2 hMaxBound_3)
      by_contra hlt
      exact hpy ((hEImpl (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have evalDerivative_2 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      hxTImpl ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (hEImpl (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [mvPolynomialEqPolynomial_24]; simp)
      rwa [aevalEqPolynomial_23] at h1
    exact (primrecSuccIdentity_80 hL hvImpl hπ hxy hLamIdentity_2 hMaxBound_3 _ hΦ polynomialEval_19 E hE
      (Polynomial.separable_X_sub_C) evalDerivative_2 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have onePosImp_3 : primrecSucc (v x) < 0 := by
      have h3 := (primrecSuccIff_17 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, primrecSuccEqZero_79] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [primrecSuccIff_5 hp hs0, primrecSuccIdentity_204 hp hx0]
      omega
    have hValuationEqBy_2 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact notTotalDegreeFinsupp hp Φ hcoefImpl hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [primrecSuccIff_45 hp (mul_ne_zero hy0 hs0), primrecSuccIdentity_54 hp hy0 hs0,
        primrecSuccIdentity_204 hp hx0]
      have := (primrecSuccIff_32 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := polynomialEqZero_29 Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (polynomialInProof_74 Φ) + X 0 * H with hGdef
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [hGdef, map_add, aevalEqPolynomial_12, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have hPderivEqPolynomial : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (polynomialInProof_74 Φ)) + X 0 * pderiv 1 H := by
      rw [hGdef, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have hPolynomialEqBy_10 : v (Polynomial.aeval (y * x⁻¹) (polynomialInProof_74 Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (polynomialInProof_74 Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (aevalLeOne_13 hp H hsle.le hValuationEqBy_2)) hsle
    have htop' := polynomialEqOne_3 hp hsep hValuationEqBy_2 hPolynomialEqBy_10
    have polynomialEval_19 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [hPderivEqPolynomial, map_add, aevalEqPolynomial_12, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (polynomialInProof_74 Φ))) := by
        rw [htop', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (aevalLeOne_13 hp _ hsle.le hValuationEqBy_2)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, htop']
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set subalgebraInProof_4 : Derivation ℂ L L := (-(x ^ 2)) • E with subalgebraSupport
    have hE0 : subalgebraInProof_4 x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := primrecSuccIdentity_80 hL hvImpl hπ hab hsle.le hValuationEqBy_2 G hG polynomialEval_19 subalgebraInProof_4 hE0
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [primrecSuccIdentity_204 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have hMultiplicative_8 : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := primrecSuccIdentity_54 hp hx2 hMultiplicative_8
    rw [show -(x ^ 2) * E π = subalgebraInProof_4 π from rfl, h3, Valuation.map_neg, primrecSuccIdentity_137 hp hx0] at h4
    omega

theorem primrecSuccIdentity_73 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, ← WithZero.coe_mul]
  ring

theorem primrecSuccIdentity_155 (a : Γ) (ha : a ≠ 0) (k : ℤ) : primrecSucc (a ^ k) = k * primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [primrecSucc, ← WithZero.coe_zpow]

theorem primrecSuccIff_72 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a = logLeNatAbs b) :
    a ≤ b ↔ primrecSucc b ≤ primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, logLeNatAbs] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem primrecSuccEqZero_104 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem primrecSuccIff_19 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ primrecSucc (v b) ≤ primrecSucc (v a) :=
  primrecSuccIff_72 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [hvImpl.1, hvImpl.1])

theorem primrecSuccIff_36 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < primrecSucc (v a) := by
  have h := primrecSuccIff_19 hvImpl one_ne_zero ha
  rw [v.map_one, primrecSuccEqZero_104] at h
  rw [← not_le, h, not_le]

theorem primrecSuccIff_66 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ primrecSucc (v a) < 0 := by
  have h2 := primrecSuccIff_19 hvImpl ha one_ne_zero
  rw [v.map_one, primrecSuccEqZero_104] at h2
  rw [← not_le, h2, not_le]

theorem primrecSuccIdentity_66 {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (v (a * b)) = primrecSucc (v a) + primrecSucc (v b) := by
  rw [v.map_mul]
  exact primrecSuccIdentity_73 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem primrecSuccIdentity_58 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : primrecSucc (v (a ^ k)) = k * primrecSucc (v a) := by
  rw [map_zpow₀]
  exact primrecSuccIdentity_155 _ ((v.ne_zero_iff).mpr ha) k

theorem primrecSuccIdentity_151 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : primrecSucc (v a⁻¹) = -primrecSucc (v a) := by
  have h := primrecSuccIdentity_58 v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem primrecSuccIdentity_30 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, PlacePrimrecSuccCondition_4 v) ∧ (∀ v, PlacePrimrecSuccCondition_4 v → v ∉ Z → primrecSucc (v g) = 0) ∧
      ∑ v ∈ Z, primrecSucc (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := finiteDimensionalEqFinrank_7 hL g ht 0
    obtain ⟨-, T2Impl, h2, s2⟩ := finiteDimensionalEqFinrank_7 hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 T2Impl := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2Impl
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 hv2Impl
      have b1Impl := (primrecSuccIff_36 a1.1.1 hg).1 a1.2
      have b2Impl := (primrecSuccIff_36 a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [primrecSuccIdentity_151 v hg] at b2Impl
      omega
    refine ⟨T1 ∪ T2Impl, ?_, ?_, ?_⟩
    · intro v hvImpl
      rcases Finset.mem_union.mp hvImpl with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v hvImpl hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨hvImpl, h⟩))
      have n2Impl : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨hvImpl, h⟩))
      rw [primrecSuccIff_36 hvImpl.1 hg] at n1
      rw [primrecSuccIff_36 hvImpl.1 (inv_ne_zero hg), primrecSuccIdentity_151 v hg] at n2Impl
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, primrecSucc (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v hvImpl => ?_
        have := (primrecSuccIff_36 ((h1 v).1 hvImpl).1.1 hg).1 ((h1 v).1 hvImpl).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ T2Impl, primrecSucc (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hvImpl => ?_
        have := (primrecSuccIff_36 ((h2 v).1 hvImpl).1.1 (inv_ne_zero hg)).1 ((h2 v).1 hvImpl).2
        rw [Int.toNat_of_nonneg this.le, primrecSuccIdentity_151 v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v hvImpl _ => ?_, by simp⟩
    rw [← hc]
    exact hvImpl.1.2 c

theorem primrecSuccEqZero_95 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, PlacePrimrecSuccCondition_4 v)
    (hout : ∀ v, PlacePrimrecSuccCondition_4 v → v ∉ U → primrecSucc (v g) = 0) : ∑ v ∈ U, primrecSucc (v g) = 0 := by
  obtain ⟨Z, hZImpl, hOIdentity_2, hZs⟩ := primrecSuccIdentity_30 hL g hg
  have e1 : ∑ v ∈ U, primrecSucc (v g) = ∑ v ∈ U ∪ Z, primrecSucc (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v hvImpl hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp hvImpl with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (hZImpl v hz) hn]
  have e2 : ∑ v ∈ Z, primrecSucc (v g) = ∑ v ∈ U ∪ Z, primrecSucc (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v hvImpl hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp hvImpl with h | h
      · exact h
      · exact absurd h hn
    rw [hOIdentity_2 v (hU v hu) hn]
  rw [e1, ← e2, hZs]

theorem oneIdentity_295 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have subgroupZMod_3 : primrecSucc (v (n : L)) = 0 := by
    rw [← e]
    exact hvImpl.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, primrecSuccIff_19 hvImpl h0 one_ne_zero, v.map_one, primrecSuccEqZero_104, subgroupZMod_3]
  · rw [← v.map_one, primrecSuccIff_19 hvImpl one_ne_zero h0, v.map_one, primrecSuccEqZero_104, subgroupZMod_3]

theorem oneBound_255 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (oneIdentity_295 hvImpl n hn).le

theorem polynomialLeOne_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (oneBound_255 hvImpl _) (pow_le_one' hx i)

theorem primrecSuccEqNatDegree_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    primrecSucc (v (Polynomial.aeval x f)) = f.natDegree * primrecSucc (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have subringIdentity_59 : primrecSucc (v x) < 0 := (primrecSuccIff_66 hvImpl hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hMvPolynomialDistinct_3 : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have hpowImpl : ∀ i : ℕ, primrecSucc (v (x ^ i)) = i * primrecSucc (v x) := by
    intro i
    have := primrecSuccIdentity_58 v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have hPrimrecSuccIdentity_25 : primrecSucc (v ((f.coeff n : L) * x ^ n)) = n * primrecSucc (v x) := by
    rw [primrecSuccIdentity_66 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      oneIdentity_295 hvImpl _ hlc, primrecSuccEqZero_104, hpowImpl]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr hMvPolynomialDistinct_3)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hMvPolynomialDistinct_3)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, primrecSuccIff_19 hvImpl hMvPolynomialDistinct_3 h0, hPrimrecSuccIdentity_25,
        primrecSuccIdentity_66 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), oneIdentity_295 hvImpl _ hc,
        primrecSuccEqZero_104, hpowImpl]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, hPrimrecSuccIdentity_25]

theorem polynomialEqPow_4 {K : Type} [Field K] (p0 p1 q0 q1Impl r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * q1Impl ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have isAdicCompleteIdeal_2 : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have cBImpl : (Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X).coeff 1 = q1Impl := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have hBBound_6 : ((Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have hPolynomialEqPow : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [isAdicCompleteIdeal_2] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have hPolynomialEqPow_2 : ((Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X) ^ b).coeff b = q1Impl ^ b := by
    simpa [cBImpl] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa hBBound_6)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa hBBound_6, hPolynomialEqPow, hPolynomialEqPow_2]

theorem mvPolynomialIdentity_684 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 q1Impl : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, q1Impl] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hexpImpl : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [hexpImpl]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (polynomialEqPow_4 p0 p1 q0 q1Impl _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (polynomialEqPow_4 p0 p1 q0 q1Impl _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (polynomialEqPow_4 p0 p1 q0 q1Impl _ (d 0) (d 1)).1 (by omega)

theorem polynomialEqMvPolynomial_20 (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem mvPolynomialIdentity_679 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) :
    ∃ xNeZeroIsHomogeneousXNotMem ContainsSpecialLinearPtsCondition : ℂ, MvPolynomial.eval ![xNeZeroIsHomogeneousXNotMem, ContainsSpecialLinearPtsCondition] Φ = 0 ∧ natDegreeNeEval c 1 xNeZeroIsHomogeneousXNotMem ContainsSpecialLinearPtsCondition 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have h0Impl : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0Impl
    have hirr := hP.vanishingIdealEqIdeal.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨hInfMvPolynomial, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have hTopEqPosOfNeZero : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hInfMvPolynomial
    omega
  have key : ∃ p0 p1 q0 q1Impl : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, natDegreeNeEval c 1 (p0 + p1 * s) (q0 + q1Impl * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : natDegreeNeEval c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [natDegreeNeEval, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(mvPolynomialIdentity_684 Φ _ le_rfl _ _ _ _).2]
        have hLogHeightEqLogHeightNonneg := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have differentiableOnBall_4 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases hH0 : H = 0
          · rw [hH0, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (hLogHeightEqLogHeightNonneg.totalDegree hH0).le
        have := (mvPolynomialIdentity_684 (K := ℂ) H _ differentiableOnBall_4 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self hLogHeightEqLogHeightNonneg] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hTopEqPosOfNeZero
        rwa [Polynomial.leadingCoeff, hInfMvPolynomial] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [natDegreeNeEval, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(mvPolynomialIdentity_684 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, polynomialEqMvPolynomial_20,
          hH, h0] at this
        simp only [natDegreeNeEval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [natDegreeNeEval]
        field_simp
        ring
  obtain ⟨p0, p1, q0, q1Impl, hcoImpl, hlinImpl⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (mvPolynomialIdentity_684 Φ _ le_rfl _ _ _ _).1 hcoImpl
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, ht0Impl⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + q1Impl * t0, ?_, hlinImpl t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at ht0Impl
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q1Impl * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + q1Impl * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at ht0Impl
  exact ht0Impl

theorem natDegreePos_10 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨xNeZeroIsHomogeneousXNotMem, ContainsSpecialLinearPtsCondition, h1, h2⟩ := mvPolynomialIdentity_679 n c f Φ x y hP
  have hx := hP.cover.2 xNeZeroIsHomogeneousXNotMem ContainsSpecialLinearPtsCondition h1 (Or.inr ⟨0, h2⟩)
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact rEqZero hc

theorem totalDegreeLePrimrecSucc (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, PlacePrimrecSuccCondition_4 v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, PlacePrimrecSuccCondition_4 v → ∀ π : L, primrecSucc (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have hmapImpl : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 rEqZero
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), hmapImpl, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have hdegImpl := natDegreePos_10 n c f Φ x y hP
  have hValueNeZero : ∀ (v : Valuation L Γ) (π : L), primrecSucc (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [primrecSucc] at h
  obtain ⟨addSubgroupSized, hTensorProductEqAlgebraMap, hMultiplicative_28, -⟩ := primrecSuccIdentity_30 hL x hx0
  set P := addSubgroupSized.filter (fun v => 1 < v x) with hPdef
  have hP' : ∀ v, v ∈ P ↔ PlacePrimrecSuccCondition_4 v ∧ 1 < v x := by
    intro v
    rw [hPdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hTensorProductEqAlgebraMap v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := hMultiplicative_28 v h1 hn
      have h4 := (primrecSuccIff_66 h1.1 hx0).1 h2
      omega
  have hPrimrecSuccIdentity_39 : ∀ v ∈ P, primrecSucc (v x) = -1 := by
    intro v hvImpl
    obtain ⟨hv1, hv2Impl⟩ := (hP' v).1 hvImpl
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((primrecSuccIdentity_70 n c f Φ x y hP E hE v hv1 π hπ).2.2 hv2Impl).1
  have hPf : ∀ v ∈ P, primrecSucc (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v hvImpl
    rw [primrecSuccEqNatDegree_3 ((hP' v).1 hvImpl).1.1 f rEqZero x ((hP' v).1 hvImpl).2, hPrimrecSuccIdentity_39 v hvImpl]
    ring
  have hPrimrecSuccIdentity_9 : ∀ v ∈ T, 0 < primrecSucc (v (Polynomial.aeval x f)) := fun v hvImpl =>
    (primrecSuccIff_36 ((hT v).1 hvImpl).1.1 hfx).1 ((hT v).1 hvImpl).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := hPrimrecSuccIdentity_9 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, PlacePrimrecSuccCondition_4 v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v hvImpl h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨hvImpl, h⟩)
    refine ⟨hx1, le_antisymm (polynomialLeOne_7 hvImpl.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨hvImpl, h⟩)
  have hUn : ∀ v ∈ T ∪ P, PlacePrimrecSuccCondition_4 v := by
    intro v hvImpl
    rcases Finset.mem_union.mp hvImpl with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have hSupportIdentity := primrecSuccEqZero_95 hL _ hfx (T ∪ P) hUn (by
    intro v hvImpl hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v hvImpl hn.1 hn.2).2, primrecSuccEqZero_104])
  have hPrimrecSuccEqNatDegree : ∑ v ∈ P, primrecSucc (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v hvImpl => by rw [hPf v hvImpl]
  rw [Finset.sum_union hdis, hPrimrecSuccEqNatDegree] at hSupportIdentity
  obtain ⟨T', hT', -, hsum'⟩ := polynomialEqTotalDegree_2 n c f Φ x y hP
  have hTT : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst hTT
  have hPrimrecSuccEqTotalDegree_2 : ∑ v ∈ T', primrecSucc (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [Int.toNat_of_nonneg (hPrimrecSuccIdentity_9 v hvImpl).le]
  have hAevalIdentity_9 : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hPrimrecSuccEqTotalDegree_2, e] at hSupportIdentity
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast hdegImpl
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨hMultiplicative_19, hNextCoeff, hMultiplicative_26, -⟩ := primrecSuccIdentity_30 hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ hMultiplicative_19 with hUdef
  have hU : ∀ v ∈ U, PlacePrimrecSuccCondition_4 v := by
    intro v hvImpl
    rcases Finset.mem_union.mp hvImpl with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact hUn v h
    · exact hNextCoeff v h
  have hSumIdentity_8 := primrecSuccEqZero_95 hL φ hφ U hU (fun v hvImpl hn => hMultiplicative_26 v hvImpl fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - primrecSucc (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have htermImpl : ∀ v ∈ U, m v + w v ≤ primrecSucc (v φ) := by
    intro v hvImpl
    have hv1 := hU v hvImpl
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := hValueNeZero v π hπ
    have h := hreg v hv1 π hπ
    have hE0 : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have hNeInProof : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') hE0
    rw [primrecSuccIff_19 hv1.1 hφ hNeInProof, primrecSuccIdentity_66 v (zpow_ne_zero _ hπ') hE0,
      primrecSuccIdentity_58 v hπ', hπ] at h
    obtain ⟨hcoordEach, NumberFieldLamCondition, hscalarImpl⟩ := primrecSuccIdentity_70 n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = primrecSucc (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [hcoordEach ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(hscalarImpl ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [NumberFieldLamCondition hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hPU : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hmSImpl : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have hwUImpl : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - primrecSucc (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub hPU]
  have coeffInProof_52 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, primrecSucc (v φ) := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, hmSImpl, hwUImpl, hSumIdentity_8, Finset.sum_const, nsmul_eq_mul] at coeffInProof_52
  have k1Impl : ∑ v ∈ T', (primrecSucc (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - primrecSucc (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [k1Impl]
  linarith

def multiplicativeOfAdd_10 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccEqN_3 (n : ℤ) : primrecSucc (multiplicativeOfAdd_10 n) = n := by
  unfold primrecSucc multiplicativeOfAdd_10
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem mulEqAdd_89 (m n : ℤ) :
    multiplicativeOfAdd_10 m * multiplicativeOfAdd_10 n = multiplicativeOfAdd_10 (m + n) := by
  unfold multiplicativeOfAdd_10
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem oneIdentity_269 : multiplicativeOfAdd_10 0 = 1 := by
  unfold multiplicativeOfAdd_10
  simp
  rfl

theorem iffUnfoldWithZero_2 (m n : ℤ) : multiplicativeOfAdd_10 m ≤ multiplicativeOfAdd_10 n ↔ n ≤ m := by
  unfold multiplicativeOfAdd_10
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem iffLtIffNotGe (m n : ℤ) : multiplicativeOfAdd_10 m < multiplicativeOfAdd_10 n ↔ n < m := by
  rw [lt_iff_not_ge, iffUnfoldWithZero_2]
  omega

theorem primrecSuccIdentity_190 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ = multiplicativeOfAdd_10 (primrecSucc γ) := by
  unfold logLeNatAbs at hl
  unfold primrecSucc multiplicativeOfAdd_10
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem primrecSuccEqZero_9 : primrecSucc (1 : Γ) = 0 := by
  rw [← oneIdentity_269, primrecSuccEqN_3]

theorem primrecSuccEqZero_68 : primrecSucc (0 : Γ) = 0 := by
  unfold primrecSucc
  simp

theorem primrecSuccIdentity_105 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) : v g = multiplicativeOfAdd_10 (primrecSucc (v g)) :=
  primrecSuccIdentity_190 _ ((Valuation.ne_zero_iff v).2 hg) (hvImpl.1 g)

theorem primrecSuccIdentity_103 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    primrecSucc (v (g * h)) = primrecSucc (v g) + primrecSucc (v h) := by
  rw [map_mul, primrecSuccIdentity_105 hvImpl hg, primrecSuccIdentity_105 hvImpl hh, mulEqAdd_89, primrecSuccEqN_3,
    primrecSuccEqN_3, primrecSuccEqN_3]

theorem primrecSuccIdentity_67 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) (n : ℕ) : primrecSucc (v (g ^ n)) = n * primrecSucc (v g) := by
  induction n with
  | zero => simp [primrecSuccEqZero_9]
  | succ k ih =>
    rw [pow_succ, primrecSuccIdentity_103 hvImpl (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem primrecSuccIdentity_14 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) : primrecSucc (v g⁻¹) = - primrecSucc (v g) := by
  have h := primrecSuccIdentity_103 hvImpl hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := primrecSuccEqZero_9
  omega

theorem primrecSuccIff_34 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) := by
  rw [primrecSuccIdentity_105 hvImpl hg, primrecSuccIdentity_105 hvImpl hh, iffUnfoldWithZero_2, primrecSuccEqN_3,
    primrecSuccEqN_3]

theorem primrecSuccIff_16 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ primrecSucc (v h) < primrecSucc (v g) := by
  rw [primrecSuccIdentity_105 hvImpl hg, primrecSuccIdentity_105 hvImpl hh, iffLtIffNotGe, primrecSuccEqN_3,
    primrecSuccEqN_3]

theorem primrecSuccIff_57 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ primrecSucc (v g) := by
  rw [primrecSuccIdentity_105 hvImpl hg, ← oneIdentity_269, iffUnfoldWithZero_2, primrecSuccEqN_3]

theorem primrecSuccIff_75 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < primrecSucc (v g) := by
  rw [primrecSuccIdentity_105 hvImpl hg, ← oneIdentity_269, iffLtIffNotGe, primrecSuccEqN_3]

theorem algebraMapEqOne_44 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [primrecSuccIdentity_105 hvImpl ((map_ne_zero _).2 hq), hvImpl.2 q, oneIdentity_269]

theorem algebraMapLeOne_48 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [algebraMapEqOne_44 hvImpl hq]

theorem oneBound_409 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := algebraMapLeOne_48 hvImpl (c : K)
  rwa [map_intCast] at h

theorem oneIdentity_326 {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (hvImpl : PlaceImpl K v) {g : L} (hg : g ≠ 0) (h : primrecSucc (v g) = 0) : v g = 1 := by
  rw [primrecSuccIdentity_105 hvImpl hg, h, oneIdentity_269]

theorem polynomialLeOne_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMapLeOne_48 hvImpl _) (pow_le_one' hr i)

theorem matrixNeZero_76 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨z1Impl, x1, y1Impl, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨z2Impl, x2Impl, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨powMemAddSubmonoid, powBoundInProof_2, hRLeY, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![z1Impl, x1, y1Impl], ![z2Impl, x2Impl, y2], ![powMemAddSubmonoid, powBoundInProof_2, hRLeY]] k j
  have castInProof_95 : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have e3Impl := congrFun h3 (Fin.castSucc i)
    simp only [natDegreeNeEval] at e1 e2 e3Impl
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 e3Impl ⊢ <;> linarith
  have hdetImpl : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, castInProof_95, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at hdetImpl
  exact zero_ne_one hdetImpl

theorem valueNeZero_393 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y)
    (K : Type) [Field K] [CharZero K] (x0 y0Impl : K) : ∃ i, natDegreeNeEval c 1 x0 y0Impl i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrixNeZero_76 c hon
  by_contra hallImpl
  simp only [not_exists, ne_eq, not_not] at hallImpl
  let matrixInProof_135 : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = matrixInProof_135 := by
    ext i j
    rfl
  have hK : matrixInProof_135.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have hvImpl : Matrix.mulVec matrixInProof_135 ![1, x0, y0Impl] = 0 := by
    ext i
    have := hallImpl (Fin.castSucc i)
    simp only [natDegreeNeEval] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrixInProof_135]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK hvImpl) 0
  simp at h0

theorem xEqAlgebraMap_6 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, natDegreeNeEval c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := matrixNeZero_76 c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, natDegreeNeEval c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [natDegreeNeEval, Fin.sum_univ_three, B, u]
  have hLogIdentity_215 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * natDegreeNeEval c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hLogIdentity_215]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem oneLeTotalDegree_3 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem degreeEqAdd_2 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem coeffNeZero_33 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := oneLeTotalDegree_3 Φ hP.vanishingIdealEqIdeal.1
  have hdegImpl := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [degreeEqAdd_2] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem totalDegreeFinsupp (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have matrixIndicatorIdentity : primrecSucc (v y) < 0 := by
    have := (primrecSuccIff_16 hvImpl one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, primrecSuccEqZero_9] at this
  have hPrimrecSuccIdentity_53 : primrecSucc (v y) < primrecSucc (v x) := (primrecSuccIff_16 hvImpl hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have hSupportEqMvPolynomial_2 : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have subgroupZMod_3 : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ primrecSucc (v (t m)) = m 0 * primrecSucc (v x) + m 1 * primrecSucc (v y) := by
    intro m hm
    have hNeInProof : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : primrecSucc (v (algebraMap ℂ L (Φ.coeff m))) = 0 := hvImpl.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero hNeInProof hxy, ?_⟩
    rw [primrecSuccIdentity_103 hvImpl hNeInProof hxy, primrecSuccIdentity_103 hvImpl (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      primrecSuccIdentity_67 hvImpl hx, primrecSuccIdentity_67 hvImpl hy, h0, zero_add]
  obtain ⟨subIff_4, hto⟩ := subgroupZMod_3 ms (MvPolynomial.mem_support_iff.1 hSupportEqMvPolynomial_2)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 subIff_4)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := subgroupZMod_3 m hm.2
    rw [primrecSuccIff_16 hvImpl hmn subIff_4, hto, hmo]
    have torsionPoints : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have hMaxEqBy_3 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast torsionPoints
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have h1Impl : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have hSubMembershipEqNNReal : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast h1Impl
      rw [h0]
      push_cast
      nlinarith
    · have h0Impl : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left hPrimrecSuccIdentity_53.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - primrecSucc (v y))]
  have hv0Impl : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ hSupportEqMvPolynomial_2, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at hv0Impl
  exact (Valuation.ne_zero_iff v).2 subIff_4 hv0Impl.symm

theorem polynomialLtOne (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with maxInProof_116
  have hy : y = r * x := by rw [maxInProof_116]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have hdegImpl : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hdegImpl m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have hRangeEqSumNonneg : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2Impl : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, hm2Impl, Nat.sub_self, pow_zero, mul_one]
    simp
  have hrestImpl : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, hm2Impl⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := hdegImpl m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (algebraMapLeOne_48 hvImpl _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [hRangeEqSumNonneg, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact hrestImpl

theorem fieldPrimrecSuccEq (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v) (hx : 1 < v x) :
    ∀ j, v (natDegreeNeEval c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : primrecSucc (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((primrecSuccIff_57 hvImpl hx0).2 h)
  have hs : v x⁻¹ < 1 := (primrecSuccIff_75 hvImpl (inv_ne_zero hx0)).2 (by
    rw [primrecSuccIdentity_14 hvImpl hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact totalDegreeFinsupp Φ (coeffNeZero_33 n c f Φ x y hP) hvImpl x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, primrecSuccIff_57 hvImpl (mul_ne_zero hy0 (inv_ne_zero hx0)),
      primrecSuccIdentity_103 hvImpl hy0 (inv_ne_zero hx0), primrecSuccIdentity_14 hvImpl hx0]
    have := (primrecSuccIff_34 hvImpl hy0 hx0).1 hyx
    omega
  intro j
  have htop := polynomialLtOne Φ hvImpl x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (natDegreeNeEval c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [natDegreeNeEval]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with starInProof_9
  have hA := polynomialLeOne_3 hvImpl A hr
  have hB := polynomialLeOne_3 hvImpl B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have hl1Impl : v l ≤ 1 := by
    rw [starInProof_9]
    apply Valuation.map_add_le v (oneBound_409 hvImpl _)
    rw [map_mul]
    exact mul_le_one' (oneBound_409 hvImpl _) hr
  have hlv : v l = 1 := by
    refine le_antisymm hl1Impl ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have hlinImpl : natDegreeNeEval c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [natDegreeNeEval, starInProof_9]
    field_simp
    ring
  rw [hlinImpl, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (oneBound_409 hvImpl _)) hs

theorem polynomialIdentity_205 {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem polynomialStrictBound_2 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) (v : Valuation L Γ) (hvImpl : PlacePrimrecSuccCondition_4 v) (hx : v x ≤ 1) :
    (∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1) ∧ (∃ j, v (natDegreeNeEval c 1 x y j) = 1) ∧
      (∀ i, v (natDegreeNeEval c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have hplImpl : PlaceImpl ℂ v := hvImpl.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact totalDegreeFinsupp Φ (coeffNeZero_33 n c f Φ x y hP) hplImpl x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1 := by
    intro i
    unfold natDegreeNeEval
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact oneBound_409 hplImpl _
    · rw [map_mul]; exact mul_le_one' (oneBound_409 hplImpl _) hx
    · rw [map_mul]; exact mul_le_one' (oneBound_409 hplImpl _) hy
  obtain ⟨x0, y0Impl, hE⟩ := mvPolynomialIff_34 hP.field.1 v hvImpl x y hx hy
  have hlinImpl : ∀ i, v (natDegreeNeEval c 1 x y i) < 1 ↔ natDegreeNeEval c 1 x0 y0Impl i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [natDegreeNeEval] using h
  have mvPowerSeriesConstantCoeff_4 : eval ![x0, y0Impl] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have hFLNePolynomial : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := polynomialIdentity_205 (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, y0Impl] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := polynomialIdentity_205 (eval ![x0, y0Impl]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := valueNeZero_393 c hP.gEqInl ℂ x0 y0Impl
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((hlinImpl j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 y0Impl mvPowerSeriesConstantCoeff_4 (Or.inr ⟨i, (hlinImpl i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, hFLNePolynomial] at h
    exact h h0

theorem valuationIdentityEqPrimrecSucc (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, PlacePrimrecSuccCondition_4 v → ∀ i, 1 ≤ valuationIdentity v (natDegreeNeEval c 1 x y) i →
      v ∈ T ∧ valuationIdentity v (natDegreeNeEval c 1 x y) i = primrecSucc (v (natDegreeNeEval c 1 x y i))) ∧
    (¬ PlacePrimrecSuccCondition ℂ (natDegreeNeEval c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧ primrecSucc (v (natDegreeNeEval c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (natDegreeNeEval c 1 x y i / natDegreeNeEval c 1 x y j) := by
  have hfieldImpl := hP.field
  have hx0 : x ≠ 0 := fun h => hfieldImpl.2.1 (h ▸ isAlgebraic_zero)
  have hNeInProof : ∀ i, natDegreeNeEval c 1 x y i ≠ 0 := hfieldImpl.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, maxCoordinateValuation v (natDegreeNeEval c 1 x y) = v (natDegreeNeEval c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (natDegreeNeEval c 1 x y i))
    exact ⟨j, hj⟩
  have valuationWithZero_4 : ∀ v : Valuation L Γ, PlaceImpl ℂ v → ∀ i, 1 < v x → valuationIdentity v (natDegreeNeEval c 1 x y) i = 0 := by
    intro v hvImpl i hx
    have h := fieldPrimrecSuccEq n c f Φ x y hP hvImpl hx
    obtain ⟨j, hj⟩ := hnA v
    unfold valuationIdentity
    rw [hj, h i, h j, sub_self]
  have honeImpl : ∀ v : Valuation L Γ, (∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1) →
      (∃ j, v (natDegreeNeEval c 1 x y j) = 1) → maxCoordinateValuation v (natDegreeNeEval c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (natDegreeNeEval c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, PlacePrimrecSuccCondition_4 v → v x ≤ 1 → ∀ i,
      valuationIdentity v (natDegreeNeEval c 1 x y) i = primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧ 0 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧
        (1 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) → v ∈ T) := by
    intro v hvImpl hx i
    obtain ⟨hle, hj, hf⟩ := polynomialStrictBound_2 n c f Φ x y hP v hvImpl hx
    refine ⟨?_, (primrecSuccIff_57 hvImpl.1 (hNeInProof i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨hvImpl, hf i ((primrecSuccIff_75 hvImpl.1 (hNeInProof i)).2 (by omega))⟩⟩
    unfold valuationIdentity
    rw [honeImpl v hle hj, primrecSuccEqZero_9, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v hvImpl i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v hvImpl hx i
      exact ⟨h3 (by omega), h1⟩
    · have := valuationWithZero_4 v hvImpl.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [PlacePrimrecSuccCondition, not_forall, not_or, not_le] at hW
    obtain ⟨v, hvImpl, ht, i, hi0Impl, hMultiplicative_25⟩ := hW
    have hnp : PlacePrimrecSuccCondition_4 v := ⟨hvImpl, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at hi0Impl hMultiplicative_25
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := valuationWithZero_4 v hvImpl i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, natDegreeNeEval c 1 x y i = algebraMap ℂ L a * natDegreeNeEval c 1 x y 0 := by
      intro i
      have halImpl : IsAlgebraic ℂ (natDegreeNeEval c 1 x y i / natDegreeNeEval c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := hfieldImpl.1.2 _ halImpl
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (hNeInProof 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := xEqAlgebraMap_6 c hP.gEqInl x y _ (hNeInProof 0) a ha
    exact hfieldImpl.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem polynomialMemO_4 {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem xMemO_18 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem valuationLtOne_201 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem valuationEqOne_202 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem polynomialEqAlgebraMap_7 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (hdegImpl : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hdegImpl]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem kaehlerDifferentialIdentity_10 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdegImpl : p.natDegree = 3) (hz : z ≠ 0)
    (hPowEqPolynomial_2 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have memComplSingletonIff : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have hzO : z ∈ O := xMemO_18 O (hPowEqPolynomial_2 ▸ polynomialMemO_4 O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have hValuationEqOne_3 := valuationLtOne_201 O hzO hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have logHeightLeFinrank := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at logHeightLeFinrank
    rw [← hPowEqPolynomial_2, ← hP'] at logHeightLeFinrank
    have ha := (hmem _).1 (polynomialMemO_4 O hO a ht)
    have hb := (hmem _).1 (polynomialMemO_4 O hO b ht)
    have hPolynomialIdentity_29 := (hmem _).1 (polynomialMemO_4 O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra hNeInProof
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne hPolynomialIdentity_29 hNeInProof
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' hValuationEqOne_3 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [logHeightLeFinrank, map_one] at this
      exact lt_irrefl _ this
    have hPolynomialDistinct : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, hzO, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have ht0Impl : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := valuationLtOne_201 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at hdegImpl
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← hdegImpl]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨hexpImpl, hRingOfIntegersIdentity⟩ := polynomialEqAlgebraMap_7 (L := L) p hdegImpl t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with ha3Impl
    set s := t⁻¹ with hs
    have hOneIdentity_14 : O.valuation a3 = 1 := by
      refine valuationEqOne_202 O ?_ (hO _) ?_
      · rw [ha3Impl]; exact (map_ne_zero _).mpr hc3
      · rw [ha3Impl, ← map_inv₀]; exact hO _
    have finsuppSingle_53 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have algebraMapInProof_153 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, hOneIdentity_14]
      rw [hOneIdentity_14]; refine finsuppSingle_53 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have integralClosureAdjoin : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, hOneIdentity_14]
      rw [O.valuation.map_neg, hOneIdentity_14]; refine finsuppSingle_53 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have hA0Impl : A ≠ 0 := by intro h; rw [h, map_zero] at algebraMapInProof_153; exact zero_ne_one algebraMapInProof_153
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at integralClosureAdjoin; exact zero_ne_one integralClosureAdjoin
    have coeffInProof_62 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, algebraMapInProof_153, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, integralClosureAdjoin, inv_one]
    have hzAImpl : z ^ 2 = t ^ 3 * A := by
      rw [hPowEqPolynomial_2, hexpImpl, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [hPowEqPolynomial_2, hexpImpl, hP', hRingOfIntegersIdentity, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply xMemO_18
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, hzAImpl]; field_simp
      rw [this]; exact mul_mem hti coeffInProof_62
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero memComplSingletonIff hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, hzAImpl]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have htargetInProof : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * hzAImpl +
        (t ^ 3 * A * z⁻¹ ^ 3) * htargetInProof + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem finiteDimensionalOfFinrankPos {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : TranscendentalAevalCondition p t z) : IsCurveFunctionField ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem kaehlerDifferentialNeZero_5 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdegImpl : p.natDegree = 3) (hD : TranscendentalAevalCondition p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ regularDifferentials ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hdegImpl
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [regularDifferentials, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := kaehlerDifferentialIdentity_10 p t z hp hdegImpl hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (primrecSuccEqLiftKaehler (finiteDimensionalOfFinrankPos hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def multiplicativeOfAdd_7 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccIdentity_74 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    γ = multiplicativeOfAdd_7 (-primrecSucc γ) := by
  unfold logLeNatAbs at hl
  unfold primrecSucc multiplicativeOfAdd_7
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem iffUnfoldWithZero_8 (k l : ℤ) : multiplicativeOfAdd_7 k ≤ multiplicativeOfAdd_7 l ↔ k ≤ l := by
  unfold multiplicativeOfAdd_7
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem mulEqAdd_170 (k l : ℤ) :
    multiplicativeOfAdd_7 k * multiplicativeOfAdd_7 l = multiplicativeOfAdd_7 (k + l) := by
  unfold multiplicativeOfAdd_7
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem oneIdentity_254 : multiplicativeOfAdd_7 0 = 1 := rfl

theorem kEqL (k l : ℤ) (h : multiplicativeOfAdd_7 k = multiplicativeOfAdd_7 l) : k = l :=
  le_antisymm ((iffUnfoldWithZero_8 k l).1 h.le) ((iffUnfoldWithZero_8 l k).1 h.ge)

theorem totalDegreeLtPrimrecSucc (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ functionFieldGenus ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := primrecSuccEqLiftKaehler hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (regularDifferentials ℂ L) := hg
  obtain ⟨inlEqZero, h1⟩ : ∃ inlEqZero : regularDifferentials ℂ L, inlEqZero ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : regularDifferentials ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨inrEqOne, h2⟩ : ∃ inrEqOne : regularDifferentials ℂ L, ∀ c : ℂ, c • inlEqZero ≠ inrEqOne := by
    by_contra h
    push Not at h
    have := finrank_le_one inlEqZero h
    omega
  set mvPolynomialAeval_74 := E.liftKaehlerDifferential (inlEqZero : Ω[L⁄ℂ]) with hφ1
  set mvPolynomialInProof_1022 := E.liftKaehlerDifferential (inrEqOne : Ω[L⁄ℂ]) with hφ2
  have e1 : (inlEqZero : Ω[L⁄ℂ]) = mvPolynomialAeval_74 • KaehlerDifferential.D ℂ L x := hD.1 inlEqZero
  have e2 : (inrEqOne : Ω[L⁄ℂ]) = mvPolynomialInProof_1022 • KaehlerDifferential.D ℂ L x := hD.1 inrEqOne
  have hMultiplicative_7 : mvPolynomialAeval_74 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have hMultiplicative_5 : mvPolynomialInProof_1022 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := mvPolynomialInProof_1022 / mvPolynomialAeval_74 with hψ
  have hDivNeZeroDistinct_2 : ψ ≠ 0 := div_ne_zero hMultiplicative_5 hMultiplicative_7
  have measurableInProof_45 : mvPolynomialAeval_74 * ψ = mvPolynomialInProof_1022 := by
    rw [hψ]
    field_simp
  have finsuppSingle_55 : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← measurableInProof_45, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact finsuppSingle_55 c hc
  have hA := finiteDimensionalEqFinrank_7 hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have hNeInProof : ∑ v ∈ T', (primrecSucc (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, hExistsNeZeroOfSumNeZero, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  obtain ⟨hN, hlt⟩ := (hT' v0).1 hExistsNeZeroOfSumNeZero
  rw [map_zero, sub_zero] at hlt
  have hG := totalDegreeLePrimrecSucc n c f Φ x y hP E hE T hT mvPolynomialAeval_74 hMultiplicative_7 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v hvImpl => by simp at hvImpl; simp [hvImpl]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v hvImpl π hπ
  by_cases hvv : v = v0
  · subst hvv
    simp only [ite_true, zpow_one, map_mul]
    have hE2Impl : v mvPolynomialInProof_1022 ≤ v (E π) := hD.2 _ inrEqOne.2 v hvImpl π hπ
    have hMultiplicative_8 : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at hE2Impl
      exact hMultiplicative_5 ((Valuation.zero_iff v).1 (le_antisymm hE2Impl zero_le))
    have hTraceIdentity_5 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [primrecSucc] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = multiplicativeOfAdd_7 (-primrecSucc (v g)) := fun g hg =>
      primrecSuccIdentity_74 _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v mvPolynomialAeval_74 * v ψ = v mvPolynomialInProof_1022 := by rw [← map_mul, measurableInProof_45]
    have maxLeMaxRightMap : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ hDivNeZeroDistinct_2, map_one]
    rw [r mvPolynomialAeval_74 hMultiplicative_7, r ψ hDivNeZeroDistinct_2, r mvPolynomialInProof_1022 hMultiplicative_5, mulEqAdd_170] at m1
    rw [r ψ⁻¹ (inv_ne_zero hDivNeZeroDistinct_2), r ψ hDivNeZeroDistinct_2, mulEqAdd_170, ← oneIdentity_254] at maxLeMaxRightMap
    rw [r ψ⁻¹ (inv_ne_zero hDivNeZeroDistinct_2), ← oneIdentity_254, lt_iff_not_ge, iffUnfoldWithZero_8] at hlt
    rw [r mvPolynomialInProof_1022 hMultiplicative_5, r (E π) hMultiplicative_8, iffUnfoldWithZero_8] at hE2Impl
    rw [r mvPolynomialAeval_74 hMultiplicative_7, r π hTraceIdentity_5, r (E π) hMultiplicative_8, hπ, mulEqAdd_170, iffUnfoldWithZero_8]
    have q1Impl := kEqL _ _ m1
    have q3Impl := kEqL _ _ maxLeMaxRightMap
    omega
  · simp only [hvv, ite_false, zpow_zero, one_mul]
    exact hD.2 _ inlEqZero.2 v hvImpl π hπ

theorem finInfStrictBound_2 (a : Fin 7) (ha : a ≠ 0) : 84 / finInf a < 84 := by
  revert ha; revert a; decide

theorem fieldKaehlerDifferential (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdegImpl : p.natDegree = 3) (hD : TranscendentalAevalCondition p t z)
    (hW : ¬ PlacePrimrecSuccCondition ℂ (natDegreeNeEval c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    ValuationPrimrecSuccCondition c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, hPowEqBy_92⟩ := primrecSuccEqLiftKaehler hL x hx
  obtain ⟨hDx, hDr⟩ := hPowEqBy_92 E hE
  obtain ⟨hω, hValueNeZero_18⟩ := kaehlerDifferentialNeZero_5 p t z hp hdegImpl hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with expInProof_161
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply hValueNeZero_18
    rw [hDx ω, h0, zero_smul]
  have hG := totalDegreeLePrimrecSucc n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v hvImpl => by simp at hvImpl) (fun _ _ => rfl)
    (fun v hvImpl π hπ => by simpa using hDr ω hω v hvImpl π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', argumentInProof, -⟩ := polynomialEqTotalDegree_2 n c f Φ x y hP
  have hTT : T' = T := by
    ext v; rw [hT', hT]
  subst hTT
  obtain ⟨v0, hv0Impl, i, h1, h6Impl⟩ := (valuationIdentityEqPrimrecSucc n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(primrecSucc (v0 (natDegreeNeEval c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases hvImpl : v = v0
    · right; subst hvImpl; simp [a0]; omega
    · left; simp [hvImpl]
  · have hle : ∀ v ∈ T', 84 / finInf (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / finInf (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, hv0Impl, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact finInfStrictBound_2 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      intro v hvImpl
      have h1 := argumentInProof v hvImpl
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / finInf (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / finInf (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def multiplicativeOfAdd_4 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccEqK_2 (k : ℤ) : primrecSucc (multiplicativeOfAdd_4 k) = k := by
  simp [multiplicativeOfAdd_4, primrecSucc]

theorem valueNeZero_639 (k : ℤ) : multiplicativeOfAdd_4 k ≠ 0 := by
  simp [multiplicativeOfAdd_4]

theorem addEqMul_78 (a b : ℤ) :
    multiplicativeOfAdd_4 (a + b) = multiplicativeOfAdd_4 a * multiplicativeOfAdd_4 b := by
  simp only [multiplicativeOfAdd_4, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem oneIdentity_291 : multiplicativeOfAdd_4 0 = 1 := by
  simp [multiplicativeOfAdd_4]; rfl

theorem iffWithZeroCoeLeCoe_3 (a b : ℤ) : multiplicativeOfAdd_4 a ≤ multiplicativeOfAdd_4 b ↔ b ≤ a := by
  simp only [multiplicativeOfAdd_4, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem primrecSuccIdentity_225 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ = multiplicativeOfAdd_4 (primrecSucc γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [multiplicativeOfAdd_4, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem primrecSuccIdentity_192 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {g : L} (hg : g ≠ 0) : v g = multiplicativeOfAdd_4 (primrecSucc (v g)) :=
  primrecSuccIdentity_225 _ ((Valuation.ne_zero_iff v).mpr hg) (hvImpl.1 g)

theorem primrecSuccIdentity_18 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    primrecSucc (v (g * h)) = primrecSucc (v g) + primrecSucc (v h) := by
  have h1 := primrecSuccIdentity_192 hvImpl hg
  have h2 := primrecSuccIdentity_192 hvImpl hh
  rw [map_mul]
  generalize primrecSucc (v g) = A at h1 ⊢
  generalize primrecSucc (v h) = B at h2 ⊢
  rw [h1, h2, ← addEqMul_78, primrecSuccEqK_2]

theorem primrecSuccIff_62 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) := by
  have h1 := primrecSuccIdentity_192 hvImpl hg
  have h2 := primrecSuccIdentity_192 hvImpl hh
  generalize primrecSucc (v g) = A at h1 ⊢
  generalize primrecSucc (v h) = B at h2 ⊢
  rw [h1, h2, iffWithZeroCoeLeCoe_3]

theorem primrecSuccEqZero_119 : primrecSucc (1 : Γ) = 0 := by
  rw [← oneIdentity_291, primrecSuccEqK_2]

theorem primrecSuccIff_40 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ primrecSucc (v g) := by
  have := primrecSuccIff_62 hvImpl hg one_ne_zero
  rwa [map_one, primrecSuccEqZero_119] at this

theorem primrecSuccIff_7 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ primrecSucc (v g) = 0 := by
  constructor
  · intro h; rw [h, primrecSuccEqZero_119]
  · intro h; rw [primrecSuccIdentity_192 hvImpl hg, h, oneIdentity_291]

theorem algebraMapEqOne_24 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [primrecSuccIff_7 hvImpl (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact hvImpl.2 q

theorem polynomialNeZero_27 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem smulDefMapMulLe_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [algebraMapEqOne_24 hvImpl hq, one_mul]

theorem polynomialLeOne_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {t : L} (ht1Impl : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (smulDefMapMulLe_2 hvImpl _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' ht1Impl i

theorem polynomialLeNatDegree_11 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (ht1Impl : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (smulDefMapMulLe_2 hvImpl _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ ht1Impl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem polynomialEqNatDegree_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {t : L} (ht1Impl : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      algebraMapEqOne_24 hvImpl (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (polynomialLeNatDegree_11 hvImpl ht1Impl.le _).trans_lt (pow_lt_pow_right₀ ht1Impl h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans ht1Impl) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem polynomialEqOne_6 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {t : L} (ht1Impl : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (hValuationLtOne : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (polynomialLeOne_9 hvImpl ht1Impl g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (polynomialLeOne_9 hvImpl ht1Impl u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := hValuationLtOne
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (polynomialLeOne_9 hvImpl ht1Impl w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem powIffPrimrecSucc_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (htrImpl : Transcendental ℂ t) (ht1Impl : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (primrecSuccPolynomial : primrecSucc (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ primrecSucc (v (Polynomial.aeval t g)) := by
  have hValueNeZero : Polynomial.aeval t π ≠ 0 := polynomialNeZero_27 htrImpl hπ.ne_zero
  have hValuationLtOne : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (polynomialLeOne_9 hvImpl ht1Impl π) fun h => ?_
    rw [primrecSuccIff_7 hvImpl hValueNeZero] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (primrecSuccIff_40 hvImpl (polynomialNeZero_27 htrImpl hg)).mp (polynomialLeOne_9 hvImpl ht1Impl g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, primrecSuccIdentity_18 hvImpl hValueNeZero (polynomialNeZero_27 htrImpl hq), primrecSuccPolynomial]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have hRangeNotMem : π ∣ g := by
        by_contra hn
        have := (primrecSuccIff_7 hvImpl (polynomialNeZero_27 htrImpl hg)).mp (polynomialEqOne_6 hvImpl ht1Impl hπ hValuationLtOne hn)
        omega
      obtain ⟨g1, rfl⟩ := hRangeNotMem
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, primrecSuccIdentity_18 hvImpl hValueNeZero (polynomialNeZero_27 htrImpl hg1), primrecSuccPolynomial] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem powEqMul_89 (k : ℤ) (n : ℕ) : multiplicativeOfAdd_4 k ^ n = multiplicativeOfAdd_4 (n * k) := by
  induction n with
  | zero => simp [oneIdentity_291]
  | succ n ih => rw [pow_succ, ih, ← addEqMul_78]; push_cast; ring_nf

theorem primrecSuccEqNatDegree_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (ht1Impl : 1 < v t) (subgroupZMod_3 : primrecSucc (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : primrecSucc (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht1Impl
    exact not_lt.mpr zero_le' ht1Impl
  rw [polynomialEqNatDegree_2 hvImpl ht1Impl hg, primrecSuccIdentity_192 hvImpl ht0Impl, subgroupZMod_3, powEqMul_89, primrecSuccEqK_2]
  ring

theorem transcendentalInProof_47 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem primrecSuccIff_48 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ primrecSucc (v g) := by
  have h := primrecSuccIff_62 hvImpl one_ne_zero hg
  rw [map_one, primrecSuccEqZero_119] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem valueNeZero_574 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem existsPolynomialAeval {L : Type} [Field L] [Algebra ℂ L] {t : L} (htrImpl : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have hDt : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have hPolynomialIdentity_48 : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, extInProof⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := hPolynomialIdentity_48 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) hDt h2
  have hgt : Polynomial.aeval t g ≠ 0 := polynomialNeZero_27 htrImpl hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt hDt, ?_, ?_⟩
  · intro i
    have h2 := hPolynomialIdentity_48 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra hallImpl
    push_neg at hallImpl
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => hallImpl i
    rw [extInProof] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem valuationIdentityEqPrimrecSucc_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, primrecSucc (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ primrecSucc (v (ℓ j))) (i : Fin 4) : valuationIdentity v ℓ i = primrecSucc (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : maxCoordinateValuation v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [primrecSuccIff_62 hvImpl (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show primrecSucc (v (ℓ i)) - primrecSucc (maxCoordinateValuation v ℓ) = primrecSucc (v (ℓ i)) - μ
  rw [hsup, hj]

theorem existsExistsMinImageUniv (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, hminImpl⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hminImpl
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k hk1Impl hPowEqBy_13 => ?_⟩
    have := hminImpl k ⟨hk1Impl, hPowEqBy_13⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 hRangeFilterIdentity => ?_⟩
    have := h i hi1
    omega

theorem existsInr (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, ha1Impl, hPowEqPowSucc_2, hex, hle⟩ := existsExistsMinImageUniv o
  by_cases h6Impl : a ≤ 6
  · obtain ⟨i, hi⟩ := hex h6Impl
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k hk1Impl hPowEqBy_13 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k hk1Impl hPowEqBy_13
  · refine ⟨(0, 0), Or.inl rfl, fun k hk1Impl hPowEqBy_13 => ?_⟩
    have := hle k hk1Impl hPowEqBy_13
    omega

theorem addLeFinInf (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / finInf a : ℕ) : ℤ) := by
  revert a b; decide


theorem natDegreeEqOne_2 {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem algebraMapEqOne_52 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (htrImpl : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, PlacePrimrecSuccCondition_4 v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      primrecSucc (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := finiteDimensionalEqFinrank_7 hL t htrImpl a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    htrImpl ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, hvImpl⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨hNMembership, hvlt⟩ := (hT v).mp hvImpl
  have hPrimrecSuccIdentity_4 : 1 ≤ primrecSucc (v (t - algebraMap ℂ L a)) := (primrecSuccIff_48 hNMembership.1 ha0).mp hvlt
  have hle : (primrecSucc (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (primrecSucc (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) hvImpl
  have ht1Impl : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le hvlt.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [algebraMapEqOne_24 hNMembership.1 ha]
  exact ⟨v, hNMembership, ht1Impl, hvlt, by omega⟩

theorem polynomialEqOne_4 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (htrImpl : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, PlacePrimrecSuccCondition_4 v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      primrecSucc (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hLogBound_46 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, hSqrtEqLeTrans_2⟩ := Polynomial.isUnit_iff.mp hLogBound_46
  obtain ⟨v, hNMembership, ht1Impl, hlt, subgroupZMod_3⟩ := algebraMapEqOne_52 hL htrImpl ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have hvalImpl : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← hSqrtEqLeTrans_2, map_mul, Polynomial.aeval_C, map_mul, algebraMapEqOne_24 hNMembership.1 hu0, mul_one]
    simp
  exact ⟨v, hNMembership, ht1Impl, hvalImpl ▸ hlt, hvalImpl ▸ subgroupZMod_3⟩

theorem vEqW_9 {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (htrImpl : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, PlacePrimrecSuccCondition_4 w ∧ 1 < w t ∧ primrecSucc (w t) = -1 ∧
      ∀ v : Valuation L Γ, PlacePrimrecSuccCondition_4 v → 1 < v t → v = w := by
  have ringKrullDimInProof : Transcendental ℂ t⁻¹ := fun h => htrImpl (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := finiteDimensionalEqFinrank_7 hL t⁻¹ ringKrullDimInProof 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    exact htrImpl (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht0Impl
  have htermImpl : ∀ v ∈ T, 1 ≤ (primrecSucc (v t⁻¹)).toNat := by
    intro v hvImpl
    obtain ⟨hNMembership, hvlt⟩ := (hT v).mp hvImpl
    have h1 := (primrecSuccIff_48 hNMembership.1 hti).mp hvlt
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v hvImpl
    by_contra hNeInProof
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hvImpl
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (primrecSucc (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair hNeInProof, hsum] at this
    have := htermImpl v hvImpl
    have := htermImpl w hw
    omega
  have hValuationEqBy_2 : (primrecSucc (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (primrecSucc (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨hNBound_6, hExpEqCeilLtAddOne⟩ := (hT w).mp hw
  have hPrimrecSuccIdentity_30 : primrecSucc (w t⁻¹) = 1 := by
    have := (primrecSuccIff_48 hNBound_6.1 hti).mp hExpEqCeilLtAddOne
    omega
  have hPrimrecSuccEqZero_12 : ∀ v : Valuation L Γ, PlaceImpl ℂ v → primrecSucc (v t) = -primrecSucc (v t⁻¹) := by
    intro v hvImpl
    have := primrecSuccIdentity_18 hvImpl ht0Impl hti
    rw [mul_inv_cancel₀ ht0Impl, map_one, primrecSuccEqZero_119] at this
    omega
  have hwt : primrecSucc (w t) = -1 := by rw [hPrimrecSuccEqZero_12 w hNBound_6.1, hPrimrecSuccIdentity_30]
  refine ⟨w, hNBound_6, ?_, hwt, ?_⟩
  · have := (primrecSuccIff_40 hNBound_6.1 ht0Impl).not.mpr (by omega)
    exact not_le.mp this
  · intro v hNMembership hvt
    apply huniq v
    rw [hT v]
    refine ⟨hNMembership, ?_⟩
    rw [primrecSuccIff_48 hNMembership.1 hti]
    have : ¬ 0 ≤ primrecSucc (v t) := fun h => absurd ((primrecSuccIff_40 hNMembership.1 ht0Impl).mpr h) (not_le.mpr hvt)
    have := hPrimrecSuccEqZero_12 v hNMembership.1
    omega

theorem fieldTranscendental (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CardSubmoduleCondition_3 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ PlacePrimrecSuccCondition_4 v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (ihxInProof_2 : IrreducibleNatDegreeCondition_2 ℂ) :
    ValuationPrimrecSuccCondition c f Φ x y T := by
  classical
  have hL : IsCurveFunctionField ℂ L := hP.field.1
  have htrImpl : Transcendental ℂ t := transcendentalInProof_47 hP.field.2.1 ht
  obtain ⟨w, hNBound_6, hw1, hMultiplicative_10, hwu⟩ := vEqW_9 hL htrImpl ht
  obtain ⟨E, hEx⟩ := (primrecSuccEqLiftKaehler hL x hP.field.2.1).1
  obtain ⟨hField_9, hValueNonneg_25, hLe_53⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, listHeightLog, hU, hcop⟩ := existsPolynomialAeval htrImpl ht (natDegreeNeEval c 1 x y) hValueNonneg_25
  have hU0Impl : ∀ i, U i ≠ 0 := fun i h0 => hValueNonneg_25 i (by rw [hU i, h0, map_zero, mul_zero])
  have hLogEqBy_25 : ∑ i, U i = 0 := by
    by_contra hNeInProof
    apply polynomialNeZero_27 htrImpl hNeInProof
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← hField_9]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left listHeightLog
  have hAddGt : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply hLe_53 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set ddImpl := Finset.univ.sup (fun i => (U i).natDegree) with hdd
  have hdle : ∀ i, (U i).natDegree ≤ ddImpl := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have hDPos : 0 < ddImpl := by
    rcases Nat.eq_zero_or_pos ddImpl with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := valuationIdentityEqPrimrecSucc n c f Φ x y hP T hT
      have hc : ∀ k, natDegreeNeEval c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := hdle k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ listHeightLog, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => polynomialEqOne_4 hL htrImpl ht hπ
  choose! vp multiplicativeInProof_11 hAlgebraicClosureEqBy_4 multiplicativeInProof_12 multiplicativeInProof_15 using hfin
  have hA := fun π : Polynomial ℂ =>
    existsExistsMinImageUniv (fun i => primrecSucc (vp π (Polynomial.aeval t (U i))))
  choose depInProof_5 depInProof_172 depInProof_165 depInProof_175 depInProof_170 using hA
  obtain ⟨aI, hMultiplicative_11, hMultiplicative_20, hMultiplicative_17, hMultiplicative_14⟩ :=
    existsExistsMinImageUniv (fun i => (ddImpl : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have hGenNeMulNeZero : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hU0Impl i
  have hFirrImpl : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have hMonicEqBy_4 : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (hFirrImpl π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - depInProof_5 π) with hm
  set r := 7 - aI with hr
  have hdegImpl : ∀ i, (U i).natDegree = ddImpl ∨
      ((U i).natDegree < ddImpl ∧ (U i).natDegree + 7 ≤ ddImpl + r) := by
    intro i
    rcases (hdle i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases h6Impl : ddImpl - (U i).natDegree ≤ 6
      · have := hMultiplicative_14 i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (hFirrImpl π hπ).ne_zero
  have hdivImpl : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' hRangeNotMem
    obtain ⟨π, hAlgebraicNumbersEqIntermediate, primrecInProof_91⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hGenNeMulNeZero hπ' (hRangeNotMem.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have hIdealIdentity_10 : π ∈ Fs := Multiset.mem_toFinset.mpr hAlgebraicNumbersEqIntermediate
    have hirr := hFirrImpl π hIdealIdentity_10
    refine (pow_dvd_pow_of_dvd primrecInProof_91.dvd 7).trans ?_
    have hmul := powIffPrimrecSucc_2 (multiplicativeInProof_11 π hirr).1 htrImpl (hAlgebraicClosureEqBy_4 π hirr) hirr (multiplicativeInProof_15 π hirr) (hU0Impl i)
    have hk1Impl : (1 : ℤ) ≤ primrecSucc (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact primrecInProof_91.symm.dvd.trans hRangeNotMem)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ primrecSucc (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := depInProof_170 π i hk1Impl (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, primrecSucc (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - depInProof_5 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - depInProof_5 π)) hIdealIdentity_10
      calc π ^ 7 ∣ π ^ (k + (7 - depInProof_5 π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - depInProof_5 π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have depCondition_6 := ihxInProof_2 U m ddImpl r hLogEqBy_25 hU0Impl hAddGt hcop hDPos ⟨i0, hi0Impl.symm⟩ hdegImpl hm0 hdivImpl
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - depInProof_5 π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (hMonicEqBy_4 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have hEt := valueNeZero_574 ht E hEx
  have ht0Impl : t ≠ 0 := fun h0 => htrImpl (h0 ▸ isAlgebraic_zero)
  have hG := totalDegreeLePrimrecSucc n c f Φ x y hP E hEx T hT (E t) hEt {w}
    (fun v => if v = w then -2 else 0)
    (by intro v hvImpl; rw [Finset.mem_singleton] at hvImpl; rw [hvImpl]; exact hNBound_6)
    (by intro v hvImpl; rw [Finset.mem_singleton] at hvImpl; simp [hvImpl]) (by
      intro v hvImpl π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := placeLeOfLtLe hL v hvImpl π hπ E t⁻¹ hinv.le
        have hPrimrecSuccIdentity_32 : primrecSucc (v t⁻¹) = 1 := by
          have := primrecSuccIdentity_18 hvImpl.1 ht0Impl (inv_ne_zero ht0Impl)
          rw [mul_inv_cancel₀ ht0Impl, map_one, primrecSuccEqZero_119] at this
          omega
        have hValueNeZero : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [primrecSucc] at hπ
        have hValuationBound_3 : v π = v t⁻¹ := by
          rw [primrecSuccIdentity_192 hvImpl.1 hValueNeZero, primrecSuccIdentity_192 hvImpl.1 (inv_ne_zero ht0Impl), hπ, hPrimrecSuccIdentity_32]
        have memComplSingletonIff_2 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * memComplSingletonIff_2
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, hValuationBound_3, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact placeLeOfLtLe hL v hvImpl π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v hvImpl h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', hHTInProof_9, -⟩ := polynomialEqTotalDegree_2 n c f Φ x y hP
  have hTB : ∀ v ∈ T, 1 ≤ primrecSucc (v (Polynomial.aeval x f)) := fun v hvImpl =>
    hHTInProof_9 v ((hT' v).mpr ((hT v).mp hvImpl))
  have hH := (valuationIdentityEqPrimrecSucc n c f Φ x y hP T hT).1
  have hclImpl := fun v : Valuation L Γ => existsInr (fun i => primrecSucc (v (natDegreeNeEval c 1 x y i)))
  choose cl hcl1 hcl2 using hclImpl
  have hspec : ∀ π ∈ Fs, depInProof_5 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ depInProof_5 π := by
    intro π hπ h6Impl
    have hirr := hFirrImpl π hπ
    have hvImpl := (multiplicativeInProof_11 π hirr).1
    obtain ⟨i, hi⟩ := depInProof_175 π h6Impl
    have hSubringIdentityEqLeMaxOfLeRight : ∀ j, primrecSucc (vp π (natDegreeNeEval c 1 x y j)) =
        primrecSucc (vp π h) + primrecSucc (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, primrecSuccIdentity_18 hvImpl listHeightLog (polynomialNeZero_27 htrImpl (hU0Impl j))]
    have hnn : ∀ j, 0 ≤ primrecSucc (vp π (Polynomial.aeval t (U j))) := fun j =>
      (primrecSuccIff_40 hvImpl (polynomialNeZero_27 htrImpl (hU0Impl j))).mp (polynomialLeOne_9 hvImpl (hAlgebraicClosureEqBy_4 π hirr) _)
    obtain ⟨j0Impl, hj0⟩ := hcop π hirr
    have hz : primrecSucc (vp π (Polynomial.aeval t (U j0Impl))) = 0 :=
      (primrecSuccIff_7 hvImpl (polynomialNeZero_27 htrImpl (hU0Impl j0Impl))).mp
        (polynomialEqOne_6 hvImpl (hAlgebraicClosureEqBy_4 π hirr) hirr (multiplicativeInProof_12 π hirr) hj0)
    have hordImpl := valuationIdentityEqPrimrecSucc_2 hvImpl (natDegreeNeEval c 1 x y) hValueNonneg_25 (primrecSucc (vp π h))
      ⟨j0Impl, by rw [hSubringIdentityEqLeMaxOfLeRight, hz, add_zero]⟩ (fun j => by rw [hSubringIdentityEqLeMaxOfLeRight]; linarith [hnn j]) i
    have hrel : valuationIdentity (vp π) (natDegreeNeEval c 1 x y) i = depInProof_5 π := by rw [hordImpl, hSubringIdentityEqLeMaxOfLeRight, hi]; ring
    obtain ⟨hvT, hab⟩ := hH (vp π) (multiplicativeInProof_11 π hirr) i (by rw [hrel]; exact_mod_cast depInProof_172 π)
    have habs : primrecSucc (vp π (natDegreeNeEval c 1 x y i)) = depInProof_5 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := hcl2 (vp π) i (by rw [habs]; exact_mod_cast depInProof_172 π)
      (by rw [habs]; exact_mod_cast h6Impl)
    exact ⟨hvT, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hMultiplicative_3 : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro h6Impl
    obtain ⟨i, hi⟩ := hMultiplicative_17 h6Impl
    have hSubringIdentityEqLeMaxOfLeRight : ∀ j, primrecSucc (w (natDegreeNeEval c 1 x y j)) = primrecSucc (w h) - (U j).natDegree := by
      intro j
      rw [hU j, primrecSuccIdentity_18 hNBound_6.1 listHeightLog (polynomialNeZero_27 htrImpl (hU0Impl j)),
        primrecSuccEqNatDegree_2 hNBound_6.1 hw1 hMultiplicative_10 (hU0Impl j)]
      ring
    have hordImpl := valuationIdentityEqPrimrecSucc_2 hNBound_6.1 (natDegreeNeEval c 1 x y) hValueNonneg_25 (primrecSucc (w h) - ddImpl)
      ⟨i0, by rw [hSubringIdentityEqLeMaxOfLeRight, hi0Impl]⟩ (fun j => by rw [hSubringIdentityEqLeMaxOfLeRight]; have := hdle j; omega) i
    have hrel : valuationIdentity w (natDegreeNeEval c 1 x y) i = aI := by rw [hordImpl, hSubringIdentityEqLeMaxOfLeRight]; omega
    obtain ⟨hvT, hab⟩ := hH w hNBound_6 i (by rw [hrel]; exact_mod_cast hMultiplicative_11)
    have habs : primrecSucc (w (natDegreeNeEval c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := hcl2 w i (by rw [habs]; exact_mod_cast hMultiplicative_11)
      (by rw [habs]; exact_mod_cast h6Impl)
    exact ⟨hvT, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra hNeInProof
    have hirr := hFirrImpl π hπ
    have hirr' := hFirrImpl π' hπ'
    have hPrimeNatAbs : ¬ π' ∣ π := fun hd => hNeInProof (Polynomial.eq_of_monic_of_associated (hMonicEqBy_4 π hπ)
      (hMonicEqBy_4 π' hπ') (hirr'.associated_of_dvd hirr hd).symm)
    have h1 := polynomialEqOne_6 (multiplicativeInProof_11 π' hirr').1 (hAlgebraicClosureEqBy_4 π' hirr') hirr' (multiplicativeInProof_12 π' hirr') hPrimeNatAbs
    rw [← heq] at h1
    have h2 := multiplicativeInProof_12 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hLe_49 : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := hAlgebraicClosureEqBy_4 π (hFirrImpl π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have hPosLogIdentity_2 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / finInf (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (finInf (cl v).2); omega
  set hcoordEach := Fs.filter (fun π => depInProof_5 π ≤ 6) with hF1Impl
  have hDepEqMemFilter : ∀ π ∈ hcoordEach, π ∈ Fs ∧ depInProof_5 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ hcoordEach, (π.natDegree : ℤ) * (10 * (7 - (depInProof_5 π : ℤ)) + 12) ≤
      ∑ v ∈ hcoordEach.image vp, (84 - ((84 / finInf (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (hDepEqMemFilter π hπ).1 π' (hDepEqMemFilter π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨hIdealIdentity_10, h6Impl⟩ := hDepEqMemFilter π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π hIdealIdentity_10 h6Impl
    rw [natDegreeEqOne_2 (hFirrImpl π hIdealIdentity_10), Nat.cast_one, one_mul]
    have := addLeFinInf (cl (vp π)).2 ⟨depInProof_5 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : hcoordEach.image vp ⊆ T := by
    intro v hvImpl
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hvImpl
    exact (hspec π (hDepEqMemFilter π hπ).1 (hDepEqMemFilter π hπ).2).1
  have hK : ∑ π ∈ hcoordEach, (π.natDegree : ℤ) * (10 * (7 - (depInProof_5 π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / finInf (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with h6Impl
    · obtain ⟨hwTImpl, hc0, hcle⟩ := hMultiplicative_3 h6Impl
      have hwn : w ∉ hcoordEach.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact hLe_49 π (hDepEqMemFilter π hπ).1 he
      have hw' := addLeFinInf (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (hcoordEach.image vp), (84 - ((84 / finInf (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hwTImpl hsub)
            (fun v _ _ => hPosLogIdentity_2 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hPosLogIdentity_2 v))
  have hMemSingletonIdentity_2 : m.natDegree = ∑ π ∈ hcoordEach, (7 - depInProof_5 π) * π.natDegree := by
    rw [hdm, hF1Impl, Finset.sum_filter_of_ne]
    intro π _ hNeInProof
    by_contra h
    exact hNeInProof (by rw [show 7 - depInProof_5 π = 0 by have := depInProof_165 π; omega, zero_mul])
  have hcast : ∀ π, ((7 - depInProof_5 π : ℕ) : ℤ) = 7 - depInProof_5 π := fun π => by have := depInProof_165 π; omega
  have hlinImpl : ∑ π ∈ hcoordEach, (π.natDegree : ℤ) * (10 * (7 - (depInProof_5 π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ hcoordEach, (π.natDegree : ℤ) := by
    rw [hMemSingletonIdentity_2]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ hcoordEach, (π.natDegree : ℤ) := by
    rw [hMemSingletonIdentity_2, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := depInProof_172 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hvImpl
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [hTB v hvImpl])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / finInf (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / finInf (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => hcl1 v, ?_⟩
  have hfin' : ((∑ v ∈ T, 84 / finInf (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [hlinImpl] at hK
    have hNatDegreeIdentity_30 : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast depCondition_6
    split_ifs at hK with h6Impl
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast hfin'

end andAssoc

theorem andAssoc : LiftCountCondition := by
  intro ihxInProof_2 finrankLog_3 hOL n c f Φ L _ _ x y hP
  obtain ⟨T, hT, argumentInProof, hsum⟩ := andAssoc.polynomialEqTotalDegree_2 n c f Φ x y hP
  have naturalInProof_44 : andAssoc.ValuationPrimrecSuccCondition c f Φ x y T → FormsNcardCondition c f Φ x y := by
    rintro ⟨cl, hclImpl, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [andAssoc.PlacePrimrecSuccCondition_4, and_assoc]), hclImpl, ?_⟩
    have hPrimrecSuccEqTotalDegree : ∑ v ∈ T, 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt hPrimrecSuccEqTotalDegree
  by_cases hg : 2 ≤ functionFieldGenus ℂ L
  · left
    apply naturalInProof_44
    have h2 := andAssoc.totalDegreeLtPrimrecSucc n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : finInf 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      intro v hvImpl
      have h1 := argumentInProof v hvImpl
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (primrecSucc (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : functionFieldGenus ℂ L ≤ 1 := by omega
    by_cases hW : PlacePrimrecSuccCondition ℂ (natDegreeNeEval c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, hNeInProof, pairInProof_27⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, htrImpl⟩ := andAssoc.valuationIdentityEqPrimrecSucc n c f Φ x y hP T hT
      exact hOL L (natDegreeNeEval c 1 x y) hP.field.1 hg1 hs0 hNeInProof pairInProof_27 htrImpl hW
    · left
      apply naturalInProof_44
      rcases finrankLog_3 ℂ L hP.field.1 hg1 (andAssoc.pointsInProof_6 hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, hdegImpl, hD⟩
      · exact andAssoc.fieldTranscendental         n c f Φ x y hP T hT t ht (ihxInProof_2 ℂ)
      · exact andAssoc.fieldKaehlerDifferential         n c f Φ x y hP T hT p t z hp hdegImpl hD hW

end Arithmetic.LevelSeven.Field
