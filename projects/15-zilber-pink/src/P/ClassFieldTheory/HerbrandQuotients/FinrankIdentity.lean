import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.UnitsMemSubgroup
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidHomMemKerMem
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldEquiv
import P.ClassFieldTheory.HerbrandQuotients.IffComapAddMonoid

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma qNeBot (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def htsImpl (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, qNeBot Q hQ⟩

private lemma valuationOfNeZeroEqOne_2 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ subgroupInProof_20 M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [powIff] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma xMembership_46 (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ subgroupInProof_41 M := by
  have hvImpl : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (hvImpl v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma valuationOfNeZeroEqOne (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ subgroupInProof_41 M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma intValuationIdentity_3 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma algebraMapIdentity_12 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (unitsInProof K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((unitsInProof K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuationIdentity_3 σ v w hw a, intValuationIdentity_3 σ v w hw b]

private lemma finiteIndexInProof_12 {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) inlInr
      have h2 := Int.emod_lt (f x) inlInr
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) inlInr
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma iffOfEquivToEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) :
    (SubmoduleFieldCondition σA n ↔ SubmoduleFieldCondition addMonoidEndInProof_9 n) ∧ cardSubmoduleField σA n = cardSubmoduleField addMonoidEndInProof_9 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv σA addMonoidEndInProof_9 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold cardSubmoduleField
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma appIdentity_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have hAevalGtElim : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (qNeBot Q hQ)
  obtain ⟨k, hk, hpowImpl⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, hAevalGtElim⟩)).exists_pow_eq_one
  have realInProof_53 : Q ^ k ≠ ⊥ := pow_ne_zero k (qNeBot Q hQ)
  have hNonZeroDivisorsEqMemNonZero : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero realInProof_53
  have hJImpl : (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, hAevalGtElim⟩ ^ k :=
    Subtype.ext (by simp)
  have hmkImpl : ClassGroup.mk0 (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [hJImpl, map_pow, hpowImpl]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff hNonZeroDivisorsEqMemNonZero).1 hmkImpl).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply realInProof_53
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' hNeInProof hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact hNeInProof (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev IdealIsMaximalCarrier (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma isMaximalInProof_3 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma underIdentity (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma idealIsMaximal_3 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (IdealIsMaximalCarrier K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, hAddLeS⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) hAddLeS ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma finrankDivisibility (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    cardIdeal K M p ∣ Module.finrank K M := by
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def equivPerm_52 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (IdealIsMaximalCarrier K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, isMaximalInProof_3 σ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma equivPermEqPow_12 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : IdealIsMaximalCarrier K M S) :
    ((equivPerm_52 S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem finrankIdentity_53 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    SubmoduleFieldCondition (addMonoidEndInProof_7 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupInProof_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      cardSubmoduleField (addMonoidEndInProof_7 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupInProof_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (IdealIsMaximalCarrier K M S) := idealIsMaximal_3 S hS
  have : Fintype (IdealIsMaximalCarrier K M S) := Fintype.ofFinite _
  have hkerImpl : ∀ Q : IdealIsMaximalCarrier K M S, (subgroupInProof_41 M).subgroupOf (subgroupInProof_45 K M S) ≤
      ((htsImpl Q.1 Q.2.1).valuationOfNeZero.comp (subgroupInProof_45 K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact valuationOfNeZeroEqOne _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : IdealIsMaximalCarrier K M S → (subgroupInProof_45 K M S ⧸ (subgroupInProof_41 M).subgroupOf (subgroupInProof_45 K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (hkerImpl Q)
  let F : Additive (subgroupInProof_45 K M S ⧸ (subgroupInProof_41 M).subgroupOf (subgroupInProof_45 K M S)) →+
      (IdealIsMaximalCarrier K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have hInjOnGtElimInr : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply xMembership_46
    intro v
    by_cases hvSImpl : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, hvSImpl⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [subgroupInProof_45, Subgroup.mem_iInf] at hy2
      exact valuationOfNeZeroEqOne_2 v _ (hy2 v.asIdeal ⟨v.isMaximal, hvSImpl⟩)
  have hequiv : ∀ q, F (addMonoidEndInProof_7 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupInProof_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) q) = addMonoidEndInProof_2 (equivPerm_52 S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (algebraMapIdentity_12 σ (htsImpl (σ⁻¹ • Q.1) (isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1))
      (htsImpl Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, addMonoidEndInProof_2 (equivPerm_52 S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective hInjOnGtElimInr
  have he : ∀ a, e (addMonoidEndInProof_7 (unitsInProof K M σ) (subgroupInProof_45 K M S) (subgroupInProof_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) a) =
        addMonoidEndInProof_4 (addMonoidEndInProof_2 (equivPerm_52 S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 fixInProof_2 appIdentity_66 using fun Q : IdealIsMaximalCarrier K M S => appIdentity_2 Q.1 Q.2.1
    have hNeInProof : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : IdealIsMaximalCarrier K M S → Mˣ := fun Q => Units.mk0 _ (hNeInProof Q)
    have hValuationBound : ∀ (Q : IdealIsMaximalCarrier K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v hvImpl
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (appIdentity_66 Q v.asIdeal v.isPrime hvImpl)
    have hval2 : ∀ Q : IdealIsMaximalCarrier K M S, (htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (htsImpl Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (fixInProof_2 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have humem : ∀ Q, u Q ∈ subgroupInProof_45 K M S := by
      intro Q
      simp only [subgroupInProof_45, Subgroup.mem_iInf]
      rintro Q' ⟨hMvPolynomialIdentity_31, hByIdentity_134⟩
      have hne' : Q' ≠ Q.1 := fun h => hByIdentity_134 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, appIdentity_66 Q Q' hMvPolynomialIdentity_31.isPrime hne',
        (Ideal.ne_top_iff_one _).1 hMvPolynomialIdentity_31.ne_top, by simp [u], by simp⟩
    let c : IdealIsMaximalCarrier K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine finiteIndexInProof_12 F.range c (fun Q h => hval2 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, humem Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (hValuationBound Q (htsImpl Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : IdealIsMaximalCarrier K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (equivPerm_52 S σ Q) = c' Q := fun Q => Subtype.ext (underIdentity σ⁻¹ Q.1)
  have hRingHomIdentity_6 : equivPerm_52 S σ ^ Module.finrank K M = 1 := by
    have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [equivPermEqPow_12, inv_pow, hOrderOfIdentity, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, hSubringGtMvPolynomial, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have htrans : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (equivPerm_52 S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have hSubgroupIdentity : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hSubgroupIdentity)
    exact ⟨i, Subtype.ext (by rw [equivPermEqPow_12, hi, hτ])⟩
  have hSLeUniv : ∀ p : S, Nat.card {Q : IdealIsMaximalCarrier K M S // c' Q = p} = cardIdeal K M p.1 := by
    intro p
    rw [cardIdeal]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨hEquivPermFinrank, hFiniteDimensionalIdentity_7, hKaehlerDifferential⟩ := powEqCard_4 (equivPerm_52 S σ) (Module.finrank K M) hn hRingHomIdentity_6 c' hc'
    hsurj htrans
  have hEquivPermIdentity_10 := iffComapAddMonoid (addMonoidEndInProof_2 (equivPerm_52 S σ)) (Module.finrank K M) hEquivPermFinrank F.range
    (addMonoidEndInProof_4 (addMonoidEndInProof_2 (equivPerm_52 S σ)) F.range hR) (fun _ => rfl)
  have hcong := iffOfEquivToEquiv _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (hEquivPermIdentity_10.1.2 hFiniteDimensionalIdentity_7), ?_⟩
  rw [hcong.2, hEquivPermIdentity_10.2, hKaehlerDifferential, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [hSLeUniv p, Nat.cast_div (finrankDivisibility p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (oneLeCardIdeal (M := M) p.1 hp).1; omega)).ne'

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
