import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.UnitsMemSubgroup
import P.ClassFieldTheory.KummerIndexBounds.SubgroupIffFractionalIdeal
import P.ClassFieldTheory.ArtinReciprocity.ComapIdentity
import P.ClassFieldTheory.ArtinReciprocity.FractionalIdealIdentity
import P.ClassFieldTheory.ArtinReciprocity.HeightOneSpectrumEqFractionalIdeal

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def heightOneSpectrum_6 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma fractionalIdealIdentity {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma toMulIdentity (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (subgroupInProof_45 K M S)) :
    (((((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)) ^ i) z).toMul :
      subgroupInProof_45 K M S) : Mˣ) = unitsInProof K M (σ ^ i) ((z.toMul : subgroupInProof_45 K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [unitsInProof]
  | succ i ih =>
    rw [pow_succ']
    change unitsInProof K M σ ((((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [unitsInProof, pow_succ', AlgEquiv.mul_apply]

private lemma toMulEqRange (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (subgroupInProof_45 K M S)) :
    ((((addMonoidEndInProof (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)) n)
      z).toMul : subgroupInProof_45 K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, unitsInProof K M (σ ^ i) ((z.toMul : subgroupInProof_45 K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z = ∑ i ∈ s, ((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [addMonoidEndInProof, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [toMulIdentity]

private lemma rangeEqAlgebraMap_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have hordImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← hordImpl, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma fractionalIdealEqZero_2 (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ subgroupInProof_45 K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ subgroupInProof_20 M Q.asIdeal 0 := by
    simp only [subgroupInProof_45, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (subgroupIffFractionalIdeal Q u).1 h

private lemma xIdentity_169 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ subgroupInProof_45 K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), unitsInProof K M (σ ^ i) x = 1) :
    ∃ y ∈ subgroupInProof_45 K M S, y / unitsInProof K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, unitsInProof, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [rangeEqAlgebraMap_2 σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : unitsInProof K M (σ ^ k) x ∈ subgroupInProof_45 K M S := subgroupMemIInfMem S (σ ^ k) x hx
      have h0 := fractionalIdealEqZero_2 S Q hQ _ hxk
      simp only [unitsInProof, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, fractionalIdealIdentity Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have htrans : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := comapIdentity_19 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [fractionalIdealIdentity_6 (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have hValuedStrictBound : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c hValuedStrictBound
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases hb0Impl : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, hb0Impl, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := heightOneSpectrumEqFractionalIdeal S hK b hb0Impl
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let lamGt_4 : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have onePoint_32 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / lamGt_4, ?_, ?_⟩
  · simp only [subgroupInProof_45, Subgroup.mem_iInf]
    rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
    have hpmImpl : (Q.under (𝓞 K)).IsMaximal := by
      haveI := isMaximalInProof_12
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := heightOneSpectrum_6 Q isMaximalInProof_12
    let p := heightOneSpectrum_6 (Q.under (𝓞 K)) hpmImpl
    refine (subgroupIffFractionalIdeal v (y / lamGt_4)).2 ?_
    have e1 : (y : M) = ((y / lamGt_4 : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [lamGt_4, Units.val_div_eq_div_val, htne]
    have h1 := fractionalIdealIdentity v ((y / lamGt_4 : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := fractionalIdealIdentity_8 p v rfl (fun h => hAddLeS (isDedekindDomainHeightOneSpectrum_8 _ hpmImpl h)) (t : K)
    have h3 := ht p hAddLeS
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from hAddLeS)]
      exact htrans v hex.choose hex.choose_spec.symm hAddLeS
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, unitsInProof, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      lamGt_4, Units.val_mk0, onePoint_32]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem cardEqOne_4 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) :
    Nat.card (KerRangeCarrier (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (addMonoidEndInProof (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ))
      (Module.finrank K M)).ker ≤
      (1 - addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        unitsInProof K M (σ ^ i) ((z.toMul : subgroupInProof_45 K M S) : Mˣ) = 1 := by
      have h0 : (addMonoidEndInProof (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupMemIInfMem S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← toMulEqRange, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := xIdentity_169 σ hσ S hK isDedekindDomainHeightOneSpectrum_8 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (KerRangeCarrier (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_45 K M S)
      (subgroupMemIInfMem S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
