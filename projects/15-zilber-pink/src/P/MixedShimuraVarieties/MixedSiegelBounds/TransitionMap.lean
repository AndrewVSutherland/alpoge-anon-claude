import P.MixedShimuraVarieties.MixedSiegelBounds.MapIsIntegralIntIsIntegralCoe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData
open NumberField IsDedekindDomain WithZero SiegelModularVarieties.hPowIdentity_8

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
  (F : Type) [Field F] [NumberField F] [Algebra F L]
def existsNumberFieldFinrank : ℕ := Nat.card {g : L ≃ₐ[ℚ] L // g ∈ subalgebraInProof u ∧ ∀ y : F, g (algebraMap F L y) = algebraMap F L y}
lemma aevalMemSubmodule_3 {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.valuation K x ≤ exp (-(n : ℤ)) := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)]
lemma valuationEqUnder_2 (x : 𝓞 F) : u.valuation L (algebraMap (𝓞 F) (𝓞 L) x : 𝓞 L) = (u.under (𝓞 F)).valuation F x ^ existsNumberFieldFinrank u F :=
  valuationEqUnder u F x
lemma up (e : ℕ) {I : Ideal (𝓞 F)} (h : (u.under (𝓞 F)).asIdeal ^ e ∣ I) :
    u.asIdeal ^ (e * existsNumberFieldFinrank u F) ∣ I.map (algebraMap (𝓞 F) (𝓞 L)) := by
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, aevalMemSubmodule_3, valuationEqUnder_2]
  refine (pow_le_pow_left' ((aevalMemSubmodule_3 _ x e).1 (Ideal.dvd_iff_le.1 h hx)) _).trans_eq ?_
  rw [← exp_nsmul]; congr 1; simp; ring
lemma transitionMapImpl (e : ℕ) {I : Ideal (𝓞 F)} (h : ¬ (u.under (𝓞 F)).asIdeal ^ (e + 1) ∣ I) :
    emultiplicity u.asIdeal (I.map (algebraMap (𝓞 F) (𝓞 L))) ≤ (e * existsNumberFieldFinrank u F : ℕ) := by
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at h
  obtain ⟨x, hx, h⟩ := h
  rw [aevalMemSubmodule_3, not_le] at h
  have x0 : (u.under (𝓞 F)).valuation F x ≠ 0 := (zero_le.trans_lt h).ne'
  rw [← exp_log x0, exp_lt_exp] at h
  refine Order.le_of_lt_add_one (lt_of_lt_of_eq (emultiplicity_lt_iff_not_dvd (k := e * existsNumberFieldFinrank u F + 1).2 fun c => ?_) (by simp))
  have := (aevalMemSubmodule_3 u _ _).1 (Ideal.dvd_iff_le.1 c (Ideal.mem_map_of_mem _ hx))
  rw [valuationEqUnder_2, ← exp_log x0, ← exp_nsmul, exp_le_exp, nsmul_eq_mul] at this
  push_cast at this h
  nlinarith [mul_le_mul_of_nonneg_left (show -(e : ℤ) ≤ _ from by omega : -(e : ℤ) ≤ log ((u.under (𝓞 F)).valuation F x))
    (Int.natCast_nonneg (existsNumberFieldFinrank u F))]
lemma mulLeCard_6 {p : ℕ} (hp : p.Prime) (e : ℕ) (h : (u.under (𝓞 F)).asIdeal ^ e ∣ Ideal.span {(p : 𝓞 F)}) :
    e * existsNumberFieldFinrank u F ≤ Nat.card (subalgebraInProof u) := by
  have h1 := up u F e h
  have h2 : ¬ (u.under (𝓞 ℚ)).asIdeal ^ (1 + 1) ∣ Ideal.span {(p : 𝓞 ℚ)} := fun c => by
    have pr : Prime (p : 𝓞 ℚ) := by
      rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
      simpa using Nat.prime_iff_prime_int.1 hp
    have := ((Ideal.prime_span_singleton_iff.2 pr).squarefree _ (by rwa [pow_add, pow_one] at c))
    exact (u.under (𝓞 ℚ)).prime.not_unit this
  have h3 := transitionMapImpl u ℚ 1 h2
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h3
  have h4 := (le_emultiplicity_of_pow_dvd h1).trans h3
  have : existsNumberFieldFinrank u ℚ = Nat.card (subalgebraInProof u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this] at h4
  exact_mod_cast h4
end

theorem metricStrictBound (A : SiegelModularVarieties.F.SubfieldCountableCondition) : SubsemiringDepCondition := by
  classical
  intro K _
  obtain ⟨N, inlInr_2, hN⟩ := aIdentity_10 K
  refine ⟨Real.log 4 + Real.log N, fun κ _ ξ k _ T lam hk hT hW => ?_⟩
  obtain ⟨L, _, _, realInProof_67⟩ := finiteDimensionalLeL k
  have : NumberField L := NumberField.of_module_finite ℚ L
  have transApply : ∀ i, ξ i ∈ k := fun i => hk ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have subalgebraInProof_15 : K ≤ k := hk ▸ le_sup_left
  have addMembership : ∀ t, t ∈ T ↔ t ∈ numberFieldHeight K ξ ∧ t ≠ ξ := fun t => by rw [← Finset.mem_coe, hT]; rfl
  let F : T → snocLast := fun t => k ⊔ IntermediateField.adjoin ℚ (Set.range t.1)
  have tFImpl : ∀ t : T, ∀ i, t.1 i ∈ F t := fun t i => le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have submoduleFrame : ∀ t, F t ≤ L := fun t => sup_le realInProof_67 (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, -, e⟩ := ((addMembership t).1 t.2).1
    have := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L ⟨ξ i, realInProof_67 (transApply i)⟩
    have e' : t.1 i = _ := (congrFun e i).trans this.symm
    rw [e']; exact Subtype.prop _))
  letI ackBound_6 : Algebra k L := (IntermediateField.inclusion realInProof_67).toRingHom.toAlgebra
  letI relIntermediateField : ∀ t, Algebra (F t) L := fun t => (IntermediateField.inclusion (submoduleFrame t)).toRingHom.toAlgebra
  have hLamEqLamSubmodule : ∀ t, NumberField (F t) := fun t =>
    have := FiniteDimensional.of_injective (IntermediateField.inclusion (submoduleFrame t)).toLinearMap 
      (IntermediateField.inclusion_injective (submoduleFrame t))
    NumberField.of_module_finite ℚ _
  have fix : ∀ (g : L ≃ₐ[ℚ] L) (E : snocLast) (s : κ → ℂ) (h : E ⊔ IntermediateField.adjoin ℚ (Set.range s) ≤ L),
      (∀ y : L, y.1 ∈ E → g y = y) → (∀ y : L, y.1 ∈ Set.range s → g y = y) →
      ∀ y : L, y.1 ∈ E ⊔ IntermediateField.adjoin ℚ (Set.range s) → g y = y := fun g E s h h1 h2 y hy => by
    have m : ∀ y : L, y.1 ∈ IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers g)) ↔ g y = y := fun y => by
      rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      exact ⟨fun c => c g (Subgroup.mem_zpowers g), fun c f hf =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 c hf⟩
    refine (m y).1 ((sup_le (fun x hx => (m ⟨x, h (le_sup_left (a := E) hx)⟩).2 (h1 _ hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => (m ⟨x, h (le_sup_right (a := E)
        (IntermediateField.subset_adjoin _ _ hx))⟩).2 (h2 _ hx)) : _ ≤ IntermediateField.lift _) hy)
  choose O hO using fun u : HeightOneSpectrum (𝓞 L) => comapEqW (algebraMap L ℂ) (u.valuation L).valuationSubring
  have NontrivialIsSaturatedCondition : ∀ u : HeightOneSpectrum (𝓞 L), (u.valuation L).IsEquiv ((O u).comap (algebraMap L ℂ)).valuation :=
    fun u => hO u ▸ Valuation.isEquiv_valuation_valuationSubring _
  have lt : ∀ (u : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L), (O u).valuation ((x : L) : ℂ) < 1 ↔ x ∈ u.asIdeal := fun u x => by
    rw [← u.valuation_lt_one_iff_mem (K := L), (NontrivialIsSaturatedCondition u).lt_one_iff_lt_one, comapIffValuation_6]; rfl
  set D := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) with hD
  have D0Impl : D ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  let U := (Ideal.finite_factors D0Impl).toFinset
  let S : ∀ t : T, Finset (HeightOneSpectrum (𝓞 (F t))) := fun t =>
    (U.filter fun u => NotInPrimeSubalgebraCondition ξ t.1 (O u)).image fun u => u.under (𝓞 (F t))
  set d := Module.finrank ℚ k with hd
  set m := primorial d * N with hm
  have hdivImpl : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le D0Impl]
    intro PrImpl primeInProof_32
    by_cases hNatDegreeLeN : PrImpl ∣ D
    swap
    · rw [emultiplicity_eq_zero.mpr hNatDegreeLeN]; exact zero_le
    let u : HeightOneSpectrum (𝓞 L) := ⟨PrImpl, (Ideal.prime_iff_isPrime primeInProof_32.ne_zero).1 primeInProof_32, primeInProof_32.ne_zero⟩
    change emultiplicity u.asIdeal _ ≤ emultiplicity u.asIdeal _
    obtain ⟨p, hp, hpP, -⟩ := NormedFieldIsUltrametricDistTheory.P.primeMemIdeal _ (u.under (𝓞 k)).prime
    by_cases pm : p ∣ m
    · obtain ⟨e, -, h1, h2⟩ := NormedFieldIsUltrametricDistTheory.P.normalizedFactorsStrictBound _ (u.under (𝓞 k)).prime p hp hpP
      refine (transitionMapImpl u k (e * d) fun c => h2 ((pow_dvd_pow _ (Nat.le_succ _)).trans c)).trans
        (le_emultiplicity_of_pow_dvd ((up u k _ ?_).mul_right _))
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd (h1.trans ?_) d
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast pm
    have dp : d < p := not_le.1 fun c => pm (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)) _)
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    have nIdentity_3 : (O u).valuation (N : ℂ) = 1 := by
      refine le_antisymm (((O u).valuation_le_one_iff _).2 (natCast_mem _ N)) (not_lt.1 fun c => ?_)
      have : (N : 𝓞 L) ∈ u.asIdeal := (lt u N).1 (by simpa using c)
      obtain ⟨x, y, e⟩ := (Nat.Coprime.cast (R := 𝓞 L) (hp.coprime_iff_not_dvd.2 fun c => pm (c.mul_left _)))
      exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ pu) (Ideal.mul_mem_left _ _ this)))
    obtain ⟨e, h1, h2⟩ := powDvdIdeal _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have natDegreeEqQ := lift (invMemNonunitsIff A) L u (O u) (NontrivialIsSaturatedCondition u) hp.ne_zero vp
    have dotProductInProof : ∀ g ∈ subalgebraInProof u, ∀ y : L, y.1 ∈ K → g y = y := fun g hg y hy => by
      obtain ⟨σ, s1, s2⟩ := natDegreeEqQ g hg
      exact Subtype.ext ((s2 y).symm.trans (hN _ σ nIdentity_3 s1 _ hy))
    let x : κ → L := fun i => ⟨ξ i, realInProof_67 (transApply i)⟩
    have matrixValuationSubring : ∀ g ∈ subalgebraInProof u, (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ realInProof_67) (dotProductInProof g hg) (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => NotInPrimeSubalgebraCondition ξ t.1 (O u)
    have logLeFinrank : Nat.card (subalgebraInProof u) ≤ existsNumberFieldFinrank u k + ∑ t ∈ T', existsNumberFieldFinrank u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ subalgebraInProof u) ⊆ (Finset.univ.filter fun g => g ∈ subalgebraInProof u ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => g ∈ subalgebraInProof u ∧ φ g = t.1 := fun g hg => by
        have hg := (Finset.mem_filter.1 hg).2
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := natDegreeEqQ g hg
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (addMembership _).2 ⟨⟨σ, hN _ σ nIdentity_3 s1, e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [existsNumberFieldFinrank, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1, fun y =>
          matrixValuationSubring g h.1 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [existsNumberFieldFinrank, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => g ∈ subalgebraInProof u ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, idealValuationSubring_2, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, infinitePlaceInProof_43, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem idealValuationSubring_2) infinitePlaceInProof_43
      have axImpl : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (submoduleFrame t) (matrixValuationSubring _ aI axImpl) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := powEqOne_4 u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI idealValuationSubring_2
      have w : _ = x i := algebraMapIdentity_73 k hp dp hn ⟨ξ i, transApply i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, axImpl] at w'
      rw [e]; exact w'
    have r := mulLeCard_6 u k hp _ h1
    refine (transitionMapImpl u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    refine (pow_dvd_pow _ (show _ ≤ ∑ t ∈ T', existsNumberFieldFinrank u (F t) by rw [add_mul] at r; omega)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 hNatDegreeLeN, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := mul_pos (primorial_pos d) inlInr_2
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have z1Impl : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have z2Impl : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm hdivImpl
  rw [map_mul, map_prod] at h1
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz z1Impl) (Finset.prod_ne_zero_iff.2 fun t _ => by exact_mod_cast nz (z2Impl t)))) h1))
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz z1Impl) (Finset.prod_ne_zero_iff.2 fun t _ => nz (z2Impl t)),
    Real.log_prod fun t _ => nz (z2Impl t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := logIdentity_19 k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e2 := logIdentity_19 k L (Ideal.span {(m : 𝓞 k)} ^ d)
  rw [map_pow Ideal.absNorm, Ideal.absNorm_span_singleton, show (m : 𝓞 k) = algebraMap ℤ (𝓞 k) m by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, map_natCast, ← hd] at e2
  have e3Impl : ∀ t : T, Real.log (Ideal.absNorm ((∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)))) ≤
      lam t * Module.finrank ℚ L := fun t => by
    have w := hW t t.2 (F t) le_sup_left (tFImpl t) (S t) fun v hvImpl => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvImpl
      exact ⟨O u, (Finset.mem_filter.1 hu).2, fun a => lt u (algebraMap (𝓞 (F t)) (𝓞 L) a)⟩
    have e := logIdentity_19 (F t) L (∏ v ∈ S t, v.asIdeal)
    rw [map_prod Ideal.absNorm, Nat.cast_prod, Real.log_prod fun v _ => by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot] at e
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F t)))
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right w n0.le
  have e4 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => e3Impl t
  rw [← Finset.sum_mul, Finset.sum_coe_sort T lam] at e4
  have lm : Real.log m ≤ (Real.log 4 + Real.log N) * d := by
    have : (m : ℝ) ≤ 4 ^ d * N := by exact_mod_cast Nat.mul_le_mul_right N (primorial_le_four_pow d)
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    nlinarith [Real.log_natCast_nonneg N]
  rw [logDiscr_2, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl e4)) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData
