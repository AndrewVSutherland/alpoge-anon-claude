import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open NumberField Module
open E (snocLast EqvSymCondition)
open Cardinal

theorem algebraMapIdentity_470 {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem countableInProof_26 (k : snocLast) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem matrixEqFinrank_4 (k : snocLast) [NumberField k] : (matrixInProof_61 k).index = finrank ℚ k := by
  have := countableInProof_26 k
  let F : valuationSubringArithmeticAction → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : valuationSubringArithmeticAction, F a = F b ↔ a⁻¹ * b ∈ matrixInProof_61 k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup valuationSubringArithmeticAction (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := algebraMapIdentity_470 (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : valuationSubringArithmeticAction ⧸ matrixInProof_61 k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def toFunRingEquiv : valuationSubringArithmeticAction →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev intermediateFieldNormalClosure (k : snocLast) : snocLast := IntermediateField.normalClosure ℚ k ℂ

instance instNormalInProof (k : snocLast) [FiniteDimensional ℚ k] : Normal ℚ (intermediateFieldNormalClosure k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def algEquivRestrictNormalHom_2 (k : snocLast) [FiniteDimensional ℚ k] : valuationSubringArithmeticAction →* (intermediateFieldNormalClosure k ≃ₐ[ℚ] intermediateFieldNormalClosure k) :=
  (AlgEquiv.restrictNormalHom (intermediateFieldNormalClosure k)).comp toFunRingEquiv

theorem algEquivRestrictNormalHomApplyEq (k : snocLast) [FiniteDimensional ℚ k] (σ : valuationSubringArithmeticAction) (x : intermediateFieldNormalClosure k) :
    ((algEquivRestrictNormalHom_2 k σ x : intermediateFieldNormalClosure k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (intermediateFieldNormalClosure k) (toFunRingEquiv σ) x

theorem powBoundInProof_1901 (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have memComplSingletonIff_2 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have hMDivisibility : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem existsIntermediateFieldFixedField (k : snocLast) [FiniteDimensional ℚ k] (N : Subgroup valuationSubringArithmeticAction) :
    ∃ L : snocLast, ∀ x, x ∈ L ↔ x ∈ intermediateFieldNormalClosure k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (algEquivRestrictNormalHom_2 k))).map (intermediateFieldNormalClosure k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (algEquivRestrictNormalHomApplyEq k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((algEquivRestrictNormalHomApplyEq k σ _).trans (hfix σ hσ))

theorem nMembership_10 (k : snocLast) [FiniteDimensional ℚ k] (N : Subgroup valuationSubringArithmeticAction) (hkN : matrixInProof_61 k ≤ N) (ρ : valuationSubringArithmeticAction)
    (hρ : ∀ x ∈ intermediateFieldNormalClosure k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : algEquivRestrictNormalHom_2 k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (algEquivRestrictNormalHom_2 k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [algEquivRestrictNormalHomApplyEq]
    exact hρ x x.2 fun σ hσ => (algEquivRestrictNormalHomApplyEq k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, hSubmoduleIdentity_25⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := hkN ((mem_fixingSubgroup_iff valuationSubringArithmeticAction).2 fun y hy => by
    have toExtInProof_19 : y ∈ intermediateFieldNormalClosure k := IntermediateField.le_normalClosure k hy
    have e1 := algEquivRestrictNormalHomApplyEq k n ⟨y, toExtInProof_19⟩
    have e2 := algEquivRestrictNormalHomApplyEq k ρ ⟨y, toExtInProof_19⟩
    rw [hSubmoduleIdentity_25] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem isGaloisIntermediateField {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def intermediateFieldFixedField {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem fullConditionEq_4 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    intermediateFieldFixedField g x = g x := rfl

theorem powBoundNumberField (hCLeH_2 : EqvSymCondition) (fixedFieldInProof : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (hD : _root_.SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (hR : _root_.SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) : SubmoduleFiniteDimensionalCondition := by
  classical
  obtain ⟨c₁, hc₁⟩ := hCLeH_2
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, submoduleMatrix_28, hCA⟩ := powBoundInProof_1901 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, hkN⟩ := hO
  have hknImpl : NumberField k := ⟨⟩
  obtain ⟨L, adjoinMembership_4⟩ := existsIntermediateFieldFixedField k N
  have hlocNoeth : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((adjoinMembership_4 y).1 hy).2 σ hσ
  have hlocMon : L ≤ intermediateFieldNormalClosure k := fun y hy => ((adjoinMembership_4 y).1 hy).1
  have frInProof_2 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion hlocMon).toLinearMap
      fun a b h => (IntermediateField.inclusion hlocMon).toRingHom.injective h
  have hOneLeLog_2 : NumberField L := ⟨⟩
  have hNlt : N ≤ matrixInProof_61 L := fun σ hσ => (mem_fixingSubgroup_iff valuationSubringArithmeticAction).2 fun y hy => hlocNoeth σ hσ y hy
  have inlInr : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le hkN
    rw [matrixEqFinrank_4 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le hNlt
    rw [matrixEqFinrank_4 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero inlInr) this
  have hFixedField : ∀ (σ : valuationSubringArithmeticAction) (x : ℂ), x ∈ intermediateFieldNormalClosure k → σ x ∈ intermediateFieldNormalClosure k := fun σ x hx =>
    (algEquivRestrictNormalHomApplyEq k σ ⟨x, hx⟩) ▸ (algEquivRestrictNormalHom_2 k σ ⟨x, hx⟩).2
  have hIntermediateFieldIdentity_4 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨hAevalEqRange, hfix⟩ := (adjoinMembership_4 x).1 hx
    refine (adjoinMembership_4 _).2 ⟨hFixedField _ _ hAevalEqRange, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let rangeIff : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, hIntermediateFieldIdentity_4 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : valuationSubringArithmeticAction))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : valuationSubringArithmeticAction) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : valuationSubringArithmeticAction))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : valuationSubringArithmeticAction) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := rangeIff.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have hValuationGt : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let FractionRingMvPolynomialCarrier := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have hNumberFieldIdentity_4 : NumberField FractionRingMvPolynomialCarrier := ⟨⟩
  have schemeInProof_20 : IsGalois FractionRingMvPolynomialCarrier L := isGaloisIntermediateField _
  let σ : L ≃ₐ[FractionRingMvPolynomialCarrier] L := intermediateFieldFixedField σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨tableInProof_18, hFilter_4⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have hMemFilterIff : ∀ b, b ∈ tableInProof_18 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [hFilter_4, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ tableInProof_18, b := ⟨_, rfl⟩
  have hd0Impl : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ tableInProof_18, b := Finset.prod_pos fun b hb => ((hMemFilterIff b).1 hb).2.1
  have hValueNonneg_55 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr hd0Impl) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, isIntegralInProof_184, hbdImpl⟩ := hc₁ FractionRingMvPolynomialCarrier L σ r' hValueNonneg_55
  have hDiscrEqHr : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ tableInProof_18, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans hDiscrEqHr)
  obtain ⟨v, hAddIdentity_11, hvImpl, -, -⟩ := fixedFieldInProof FractionRingMvPolynomialCarrier L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm isIntegralInProof_184
  have hρ : τ⁻¹ * v.σ ∈ N := nMembership_10 k N hkN _ fun x hAevalEqRange hfix => by
    have hxL : x ∈ L := (adjoinMembership_4 x).2 ⟨hAevalEqRange, hfix⟩
    have e' : v.σ x = τ x := (hvImpl ⟨x, hxL⟩).trans (hValuationGt ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have isDedekindDomainHeightOneSpectrum_8 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨hPrimeFactorsEqMemPrimeFactors, hHasDerivAtIdentity, -⟩ := hℓ
    refine ⟨hPrimeFactorsEqMemPrimeFactors, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, hNeInProof⟩ := hR L ℓ hPrimeFactorsEqMemPrimeFactors (Int.natCast_dvd.2 hHasDerivAtIdentity)
    exact hNeInProof (hlocNoeth σ' (hU ℓ O σ' hPrimeFactorsEqMemPrimeFactors hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hPrNePolynomial : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg isDedekindDomainHeightOneSpectrum_8 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hPrNePolynomial ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hPrNePolynomial)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hidx0 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hLogIdentity_205 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have hLogEqLogNonneg_53 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hLogLeAdd_3 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLdNonneg : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans hLogIdentity_205) hS0 (by positivity)
  have hLogEqLogNonneg_31 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have hLogIdentity_188 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ tableInProof_18, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ tableInProof_18, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have n2Impl : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have toNNRealSubmodule : ∀ b ∈ tableInProof_18, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((hMemFilterIff b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 n2Impl) (Finset.prod_ne_zero_iff.2 toNNRealSubmodule), Real.log_mul n1 n2Impl,
      Real.log_prod toNNRealSubmodule]
  have hRangeEqInfinitePlace : ∑ b ∈ tableInProof_18, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ tableInProof_18, Real.log b ≤ ∑ b ∈ tableInProof_18, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((hMemFilterIff b).1 hb).2.1) ((hMemFilterIff b).1 hb).2.2
      _ = tableInProof_18.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFilter_4 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_53)
  have setInProof_2 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowEqPowLePowRight_92 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowEqPowLePowRight_24 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hLogLeAdd_3 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_53) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_24 (Nat.cast_nonneg _)
  have hbrImpl : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [hLogIdentity_188]
    push_cast
    nlinarith
  have hColIdentityNonneg : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := hbdImpl
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ hColIdentityNonneg hbrImpl _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, hAddIdentity_11, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ tableInProof_18, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((hMemFilterIff p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end PureShimura.GaloisRepresentations
