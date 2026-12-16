import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace sumsHSfin

open UniqueFactorizationMonoid

theorem powIffNormalizedFactors_2 {R : Type*} [CommRing R] [IsDedekindDomain R] {P I : Ideal R}
    (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

theorem algebraMapDivisibility_2 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem normalizedFactorsBound (hloc : AbelianHeights.NumberFieldIsGaloisCondition_28) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (P : Ideal (𝓞 L)) (hPprime : P.IsPrime) (hPNeBot : P ≠ ⊥) (hwS : P.under (𝓞 F) ∈ S)
    (hX : Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
      (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥) :
    (normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))).count P + 1 ≤
      (normalizedFactors (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)))).count P := by
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with hAlgebraMapEqEval
  have multinomialInProof_3 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime hPNeBot hPprime).irreducible
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hPNeBot
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have hn0Impl : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr hn0Impl
  have hIrreducibleEqIdeal : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (powIffNormalizedFactors_2 hIrreducibleEqIdeal hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [powIffNormalizedFactors_2 hIrreducibleEqIdeal hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (powIffNormalizedFactors_2 hPirr hY m).mpr le_rfl
  have hm2Impl : ¬ P ^ (m + 1) ∣ Y := by
    rw [powIffNormalizedFactors_2 hPirr hY]
    omega
  have hnd := hloc F L P hPNeBot (c + 1) m hnj hm1 hm2Impl
  rw [powIffNormalizedFactors_2 hPirr multinomialInProof_3] at hnd
  have hspanImpl : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, hAlgebraMapEqEval, hspanImpl]
    exact mul_dvd_mul (algebraMapDivisibility_2 f hc) (algebraMapDivisibility_2 f (Finset.dvd_prod_of_mem _ hwS))
  have realInProof_58 := (powIffNormalizedFactors_2 hPirr hX m).mp (hm1.trans hYX)
  omega

theorem mulIdentity_10 (hloc : AbelianHeights.NumberFieldIsGaloisCondition_28) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (T : Finset (Ideal (𝓞 L)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w)
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S) :
    differentIdeal (𝓞 F) (𝓞 L) * ∏ P ∈ T, P ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) := by
  classical
  set X : Ideal (𝓞 L) := Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
    (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) with hAlgebraMapEqEval
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have multinomialInProof_3 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPrimeIdentity_2 : ∀ P ∈ T.val, Prime P := fun P hP ↦
    Ideal.prime_of_isPrime (hT P hP).2.1 (hT P hP).1
  have hPi : ∏ P ∈ T, P = T.val.prod := (Finset.prod_val T).symm
  have hProdDistinct : ∏ P ∈ T, P ≠ 0 := by
    rw [hPi]
    exact Multiset.prod_ne_zero_of_prime _ hPrimeIdentity_2
  have hnfImpl : normalizedFactors (∏ P ∈ T, P) = T.val := by
    rw [hPi]
    exact normalizedFactors_prod_of_prime hPrimeIdentity_2
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero multinomialInProof_3 hProdDistinct) hX,
    normalizedFactors_mul multinomialInProof_3 hProdDistinct, hnfImpl, Multiset.le_iff_count]
  intro P
  rw [Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L)) ∨ P ∈ T
  · obtain ⟨hPp, hPNeBot, hwS⟩ : P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S := by
      rcases hP with hP | hP
      · have hPprime : Prime P := prime_of_normalized_factor P hP
        have hPNeBot : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have : P.IsPrime := Ideal.isPrime_of_prime hPprime
        refine ⟨this, hPNeBot, ?_⟩
        by_contra hwS
        have hw : P.under (𝓞 F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hPNeBot
        exact dvd_differentIdeal_iff.mp (dvd_of_mem_normalizedFactors hP)
          (hS _ inferInstance hw hwS P inferInstance inferInstance)
      · exact hT P hP
    have h1 := normalizedFactorsBound hloc F L S P hPp hPNeBot hwS hX
    rw [← hAlgebraMapEqEval] at h1
    have h2 : T.val.count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup P
    omega
  · simp only [not_or] at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr (by simpa using hP.2)]
    simp

attribute [local instance] FractionRing.liftAlgebra in
theorem idealIdentity_96 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem idealEqFinrank_4 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, idealIdentity_96, map_prod]

end sumsHSfin

theorem sumsHSfin : AbelianHeightsPointsCondition := by
  intro hloc sumsImpl F L _ _ _ _ _ _ S hSfinImpl isDedekindDomainHeightOneSpectrum_8
  classical
  have hFinrankIdentity_6 : (aevalEqZero_3 L S).Finite := (sumsImpl.2.2.1 F L).2.1 S hSfinImpl
  set S' : Finset (Ideal (𝓞 F)) := hSfinImpl.toFinset.image (fun w ↦ w.maximalIdeal.asIdeal)
    with hS'
  set T : Finset (Ideal (𝓞 L)) := hFinrankIdentity_6.toFinset.image (fun v ↦ v.maximalIdeal.asIdeal)
    with hT
  have hunr : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw hNeInProof hnot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨w, hw, hNeInProof⟩
    have hvImpl : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
    have hmem : FinitePlace.mk v ∉ S := fun h ↦
      hnot (Finset.mem_image.mpr ⟨_, hSfinImpl.mem_toFinset.mpr h, by rw [hvImpl]⟩)
    have := isDedekindDomainHeightOneSpectrum_8 _ hmem
    rwa [hvImpl] at this
  have hPowEqPolynomial : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S' := by
    intro P hP
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, hvw⟩ := hFinrankIdentity_6.mem_toFinset.mp hvImpl
    refine ⟨v.maximalIdeal.isPrime, v.maximalIdeal.ne_bot, ?_⟩
    rw [hvw]
    exact Finset.mem_image.mpr ⟨w, hSfinImpl.mem_toFinset.mpr hw, rfl⟩
  have hInjectiveEqAlgebraMap_3 : ∀ x ∈ hSfinImpl.toFinset, ∀ y ∈ hSfinImpl.toFinset,
      (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hInjectiveEqLinearMap : ∀ x ∈ hFinrankIdentity_6.toFinset, ∀ y ∈ hFinrankIdentity_6.toFinset,
      (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hpS : primeSum S = ∑ w ∈ S', Real.log (Ideal.absNorm w) := by
    rw [primeSum, finsum_mem_eq_finite_toFinset_sum _ hSfinImpl, hS', Finset.sum_image hInjectiveEqAlgebraMap_3]
  have hCoeffMemComap : primeSum (aevalEqZero_3 L S) = ∑ P ∈ T, Real.log (Ideal.absNorm P) := by
    rw [primeSum, finsum_mem_eq_finite_toFinset_sum _ hFinrankIdentity_6, hT, Finset.sum_image hInjectiveEqLinearMap]
  have hPosIffNeZeroIdentity : ∀ w ∈ S', (0 : ℝ) < Ideal.absNorm w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hPosOfMulPosRightIdentity : ∀ P ∈ T, (0 : ℝ) < Ideal.absNorm P := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hdvd := sumsHSfin.mulIdentity_10 hloc F L S' T hunr hPowEqPolynomial
  have hdivImpl := map_dvd Ideal.absNorm hdvd
  rw [map_mul, sumsHSfin.idealEqFinrank_4, map_prod] at hdivImpl
  have hn : 0 < finrank F L := finrank_pos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealEqProdPos : (0 : ℝ) < ∏ w ∈ S', (Ideal.absNorm w : ℝ) := Finset.prod_pos hPosIffNeZeroIdentity
  have hIdealEqProdPos_2 : (0 : ℝ) < ∏ P ∈ T, (Ideal.absNorm P : ℝ) := Finset.prod_pos hPosOfMulPosRightIdentity
  have hpos : (0 : ℝ) < (finrank F L : ℝ) ^ finrank ℚ L *
      (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L :=
    mul_pos (pow_pos hn' _) (pow_pos hIdealEqProdPos _)
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ∏ P ∈ T, (Ideal.absNorm P : ℝ) ≤
      (finrank F L : ℝ) ^ finrank ℚ L * (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) hdivImpl
    exact_mod_cast this
  have key := Real.log_le_log (mul_pos hD hIdealEqProdPos_2) hle
  rw [Real.log_mul hD.ne' hIdealEqProdPos_2.ne', Real.log_prod (fun P hP ↦ (hPosOfMulPosRightIdentity P hP).ne'),
    Real.log_mul (pow_pos hn' _).ne' (pow_pos hIdealEqProdPos _).ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun w hw ↦ (hPosIffNeZeroIdentity w hw).ne')] at key
  have htower :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hDF : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hNumberFieldIdentity_2 : |(NumberField.discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
        |(NumberField.discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, htower]
    push_cast
    ring
  have hLogIdentity_11 : Real.log |(NumberField.discr L : ℝ)| =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) +
        finrank F L * Real.log |(NumberField.discr F : ℝ)| := by
    rw [hNumberFieldIdentity_2, Real.log_mul hD.ne' (pow_pos hDF _).ne', Real.log_pow]
  rw [hLogIdentity_11, hpS, hCoeffMemComap]
  linarith

end Arithmetic.MilnorWood.CoversAndRothBounds
