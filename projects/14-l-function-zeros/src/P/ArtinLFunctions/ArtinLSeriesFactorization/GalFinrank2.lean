module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalFinitePrimesOver
public import P.ArtinLFunctions.ArtinLSeriesFactorization.CardIdentity

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition.CoeFrobeniusAlgEquivOfAlgebraicTheory

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem asIdealInProof_3 (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem cardBound_310 (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := asIdealInProof_3 v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem idealEqCard_3 (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem cardIdentity_178 (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem cardIffAsIdeal (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := asIdealInProof_3 v
  have hq2Impl := cardBound_310 v
  have hcard := cardIdentity_178 v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have hCardIdentity_5 : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective hq2Impl h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hCardIdentity_5,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem ncardAsIdealMem (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ idealGal (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have hsetImpl : {x ∈ idealGal (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, comapAlgebraMap_11, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨comapAlgebraMap_11.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', hQInProof_4⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', hQInProof_4.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (cardIffAsIdeal v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, comapAlgebraMap_11, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨comapAlgebraMap_11.symm⟩
      refine hf ((cardIffAsIdeal v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [hsetImpl]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem ncardAsIdeal (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (idealGal (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, comapAlgebraMap_11⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := comapAlgebraMap_11
  have h1 := ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory.cardIdentity_74 v j Q hQ comapAlgebraMap_11.over.symm
  have hIdealIdentity_16 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  rw [cardIdentity_178 v Q, ← pow_mul, ← hIdealIdentity_16] at h1
  have h2 := Nat.pow_right_injective (cardBound_310 v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← hIdealIdentity_16, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem heightOneSpectrumEqAsIdeal_6 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have himgImpl : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, comapAlgebraMap_11⟩
      have hNeInProof : Q ≠ ⊥ := by
        intro h
        have hvImpl := comapAlgebraMap_11.over
        rw [h] at hvImpl
        exact v.ne_bot (hvImpl.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, hNeInProof⟩, comapAlgebraMap_11.over.symm, rfl⟩
  rw [← himgImpl, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem valuationSubringEqAsIdeal (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (valuationSubringInProof_3 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : valuationSubringInProof_3.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ valuationSubringInProof_3.2 ∧
          Ideal.absNorm valuationSubringInProof_3.1.asIdeal ^ valuationSubringInProof_3.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / valuationSubringInProof_3.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with eNNReal_17
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with toFinsetInProof_2
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, comapAlgebraMap_11⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := comapAlgebraMap_11
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := cardIdentity_178 v Q
    rw [← eNNReal_17, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← comapAlgebraMap_11.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [idealEqCard_3]; exact cardBound_310 v
  have hcondImpl : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [idealEqCard_3, idealEqCard_3, cardIdentity_178 v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have hFinrankIdentity_6 : A.Finite := ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory.heightOneSpectrumEqAsIdeal_3 (K := F) E v
  have hS : {valuationSubringInProof_3 : HeightOneSpectrum (𝓞 E) × ℕ |
      valuationSubringInProof_3.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ valuationSubringInProof_3.2 ∧
        Ideal.absNorm valuationSubringInProof_3.1.asIdeal ^ valuationSubringInProof_3.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with hFEqMvPolynomial
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (hcondImpl w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) hFEqMvPolynomial) hf,
          (hcondImpl w' hw' _).2 (Nat.mul_div_cancel' hFEqMvPolynomial)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact hFEqMvPolynomial ⟨k, ((hcondImpl w hw k).1 hN).symm⟩
  change ∑ᶠ valuationSubringInProof_3 ∈ {valuationSubringInProof_3 : HeightOneSpectrum (𝓞 E) × ℕ |
      valuationSubringInProof_3.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ valuationSubringInProof_3.2 ∧
        Ideal.absNorm valuationSubringInProof_3.1.asIdeal ^ valuationSubringInProof_3.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / valuationSubringInProof_3.2 = _
  rw [hS]
  split_ifs with hFEqMvPolynomial
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ hFinrankIdentity_6]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A hFinrankIdentity_6, toFinsetInProof_2, heightOneSpectrumEqAsIdeal_6,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem galFinrank [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    idealGalNcard (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (valuationSubringInProof_3 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : valuationSubringInProof_3.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ valuationSubringInProof_3.2 ∧
          Ideal.absNorm valuationSubringInProof_3.1.asIdeal ^ valuationSubringInProof_3.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / valuationSubringInProof_3.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have hIdealIdentity_16 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  have hd0Impl : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have hFinitePlaceIdentity_5 := ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory.asIdealIsMaximal (L := E) v j
  have hnum : ∑ᶠ x ∈ idealGal (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ idealGal (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hFinitePlaceIdentity_5, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold idealGalNcard
  rw [hnum, ncardAsIdealMem, ncardAsIdeal, valuationSubringEqAsIdeal v j hj, ← hIdealIdentity_16]
  split_ifs with hFEqMvPolynomial
  · obtain ⟨t, rfl⟩ := hFEqMvPolynomial
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => hd0Impl (by rw [← hIdealIdentity_16, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      hd0Impl (by rw [← hIdealIdentity_16, h, zero_mul, mul_zero])
    have rEqZero : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      hd0Impl (by rw [← hIdealIdentity_16, h, mul_zero, mul_zero])
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero rEqZero)]
    push_cast
    field_simp
  · simp

end ArtinLSeries.FiniteDimensionalSubalgebraCondition.CoeFrobeniusAlgEquivOfAlgebraicTheory
