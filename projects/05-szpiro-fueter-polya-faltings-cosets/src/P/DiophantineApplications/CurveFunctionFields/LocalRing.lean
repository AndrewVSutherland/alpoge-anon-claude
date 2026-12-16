module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
namespace CharZeroTranscendentalCondition_20
open Polynomial IntermediateField

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])

abbrev aevalAdjoinSimple_5 : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra

attribute [local instance] aevalAdjoinSimple_5

theorem algebraMapEqAeval_28 (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a

theorem aevalMemAdjoin (O : ValuationSubring K) (hk : AlgebraMapCondition_8 k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)

theorem valuationEqOne_10 (hP : Irreducible P) (O : ValuationSubring K) (hO : ArithmeticHeightTransferCondition k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (aevalMemAdjoin k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have hvImpl := (O.valuation_le_one_iff _).mpr (aevalMemAdjoin k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (aevalMemAdjoin k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' hvImpl)

theorem xMemO_2 (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx


variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]

theorem isFractionRingInProof_5 : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [algebraMapEqAeval_28] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [algebraMapEqAeval_28] using hrs)⟩

attribute [local instance] isFractionRingInProof_5

include hP in
theorem idealSpan_28 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime

attribute [local instance] idealSpan_28

theorem idealLeNonZeroDivisors : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))

abbrev localRingImpl : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (idealLeNonZeroDivisors k P)

instance : IsLocalization.AtPrime (localRingImpl k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing (localRingImpl k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsDiscreteValuationRing (localRingImpl k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _

theorem isLocalizationEqAeval (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (localRingImpl k t P) c s : localRingImpl k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (localRingImpl k t P) c s
  have h' := congrArg (fun x : localRingImpl k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [algebraMapEqAeval_28] using h'

theorem localRingIffAeval (x : K) :
    (∃ a : localRingImpl k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), isLocalizationEqAeval k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, isLocalizationEqAeval k t P a _⟩


theorem algebraMapIdentity_594 (a : localRingImpl k t P) :
    algebraMap (localRingImpl k t P) K a = ((a : k⟮t⟯) : K) := rfl

theorem oMembership_67 (O : ValuationSubring K) (hO : ArithmeticHeightTransferCondition k K t P O) (a : localRingImpl k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (localRingIffAeval k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (aevalMemAdjoin k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, valuationEqOne_10 k t P hP.out O hO b hb, inv_one]

theorem aevalAlgebraMap_2 (V : ValuationSubring K) (hA : ∀ a : localRingImpl k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : ArithmeticHeightTransferCondition k K t P V := by
  have aevalEqEvalEval : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [algebraMapEqAeval_28] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using aevalEqEvalEval (C c), by simpa using aevalEqEvalEval X, hlt⟩


variable [FiniteDimensional k⟮t⟯ K]

theorem valuationSubringIffIsIntegral (x : K) : x ∈ valuationSubringInProof_41 k K t P ↔ IsIntegral (localRingImpl k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => xMemO_2 _ O (oMembership_67 k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (localRingImpl k t P) K).toSubring := hint
  obtain ⟨V, hbasisInProof, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : localRingImpl k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    hbasisInProof ((integralClosure (localRingImpl k t P) K).algebraMap_mem a)
  have aevalEqEvalEval : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [algebraMapEqAeval_28] using hA (algebraMap k[X] _ a)
  have hk : AlgebraMapCondition_8 k K V := fun c => by simpa using aevalEqEvalEval (C c)
  have htV : t ∈ V := by simpa using aevalEqEvalEval X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (aevalEqEvalEval P)) (not_lt.mp hlt)
  refine hxV (xMemO_2 k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (localRingIffAeval k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]

variable [CharZero k]

instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance

instance : IsDedekindDomain (integralClosure (localRingImpl k t P) K) :=
  integralClosure.isDedekindDomain (localRingImpl k t P) k⟮t⟯ K

instance : IsFractionRing (integralClosure (localRingImpl k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K

instance : Module.Finite (localRingImpl k t P) (integralClosure (localRingImpl k t P) K) :=
  IsIntegralClosure.finite (localRingImpl k t P) k⟮t⟯ K _



instance : Module.IsTorsionFree (localRingImpl k t P) (integralClosure (localRingImpl k t P) K) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (localRingImpl k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')

end CharZeroTranscendentalCondition_20

section Dedekind
namespace CharZeroTranscendentalCondition_20
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]

theorem asIdealIffAssociates {Q I : Ideal R} [hQ : Q.IsPrime] (hAevalGtElim : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime hAevalGtElim hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]

theorem iEqJ_20 {I J : Ideal R} (hI : I ≠ ⊥) (hJImpl : J ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      Multiset.count Q (normalizedFactors I) = Multiset.count Q (normalizedFactors J)) : I = J := by
  have hf : normalizedFactors I = normalizedFactors J := by
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · have hp : Prime Q := by
        rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
      exact h Q (Ideal.isPrime_of_prime hp) (by simpa using hp.ne_zero)
    · push Not at hQ
      rw [Multiset.count_eq_zero.mpr hQ.1, Multiset.count_eq_zero.mpr hQ.2]
  exact associated_iff_eq.mp ((prod_normalizedFactors hI).symm.trans
    (hf ▸ prod_normalizedFactors hJImpl))

omit [DecidableEq (Ideal R)] in
theorem powDvdRadical {Q I : Ideal R} [hQ : Q.IsPrime] (hAevalGtElim : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hC0Impl : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
  have hle : Q * C ≤ I.radical := by
    intro x hx
    have hx2 : x ^ 2 ∈ I.radical := by
      have := Ideal.pow_mem_pow hx 2
      rw [mul_pow] at this
      rw [hC]
      exact Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) this
    have hx' : x ∈ I.radical.radical := ⟨2, hx2⟩
    rwa [Ideal.radical_idem] at hx'
  rw [hC, ← Ideal.dvd_iff_le, pow_two, mul_assoc] at hle
  have hqcImpl : Q * C ≠ 0 := mul_ne_zero (by simpa using hAevalGtElim) (by simpa using hC0Impl)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hqcImpl).mp h1)))

end CharZeroTranscendentalCondition_20
end Dedekind


namespace CharZeroTranscendentalCondition_20
open Polynomial IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]

attribute [local instance] aevalAdjoinSimple_5 isFractionRingInProof_5 idealSpan_28

abbrev integralClosureLocalRing : integralClosure (localRingImpl k t P) K :=
  algebraMap (localRingImpl k t P) _ (algebraMap k[X] (localRingImpl k t P) P)

theorem aevalIdentity_716 : (integralClosureLocalRing k t P : K) = aeval t P := by
  change algebraMap (localRingImpl k t P) K (algebraMap k[X] _ P) = _
  rw [algebraMapIdentity_594, Subalgebra.coe_algebraMap, algebraMapEqAeval_28]

theorem valueNeZero_413 : integralClosureLocalRing k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (localRingImpl k t P) K => (x : K)) h
  simp only [aevalIdentity_716, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')

theorem maximalIdealEqIdeal_3 :
    (maximalIdeal (localRingImpl k t P)).map (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K)) =
      Ideal.span {integralClosureLocalRing k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (localRingImpl k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem maximalIdealLeQ (Q : Ideal (integralClosure (localRingImpl k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (localRingImpl k t P)).map (algebraMap (localRingImpl k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have hNeInProof : Q.comap (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (localRingImpl k t P) hQ
  have : (Q.comap (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance hNeInProof
  exact (IsLocalRing.eq_maximalIdeal this).ge

variable [FiniteDimensional k⟮t⟯ K] [CharZero k]

abbrev localRingInProof_2 : Algebra ℚ (localRingImpl k t P) :=
  ((algebraMap k[X] (localRingImpl k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra

theorem differentIdealNeBot :
    differentIdeal (localRingImpl k t P) (integralClosure (localRingImpl k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (localRingImpl k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp

theorem differentIdealEqMaximalIdeal (hT : IsDomainIsDedekindDomainCondition) :
    differentIdeal (localRingImpl k t P) (integralClosure (localRingImpl k t P) K) *
      ((maximalIdeal (localRingImpl k t P)).map (algebraMap (localRingImpl k t P) _)).radical =
      (maximalIdeal (localRingImpl k t P)).map (algebraMap (localRingImpl k t P) _) := by
  classical
  let _ := localRingInProof_2 k t P
  set I := (maximalIdeal (localRingImpl k t P)).map
    (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K)) with hIdef
  set D := differentIdeal (localRingImpl k t P) (integralClosure (localRingImpl k t P) K)
  have hp : maximalIdeal (localRingImpl k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [hIdef, maximalIdealEqIdeal_3, Ne, Ideal.span_singleton_eq_bot]
    exact valueNeZero_413 k t P
  have hD : D ≠ ⊥ := differentIdealNeBot k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hRMembership : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine iEqJ_20 hRMembership hI fun Q hQ hAevalGtElim => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have hMvPolynomialIdentity_15 : I ≤ Q := maximalIdealLeQ k t P Q hAevalGtElim
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (asIdealIffAssociates hAevalGtElim hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hMvPolynomialIdentity_15)
  have hdvd : Q ^ e ∣ I := (asIdealIffAssociates hAevalGtElim hI e).mpr le_rfl
  have hPrimeNatAbs : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (asIdealIffAssociates hAevalGtElim hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (asIdealIffAssociates hAevalGtElim hD _).mp (pow_sub_one_dvd_differentIdeal_aux (localRingImpl k t P) k⟮t⟯ K Q
      (by omega) hp hdvd)
  have hD2Impl : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd hPrimeNatAbs ((asIdealIffAssociates hAevalGtElim hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (asIdealIffAssociates hAevalGtElim hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr hMvPolynomialIdentity_15)
  have hR2Impl : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact powDvdRadical hAevalGtElim hI ((asIdealIffAssociates hAevalGtElim hR 2).mpr (by omega))
  omega


omit [CharZero k] in
theorem valuationLtOne_120 (y : K) :
    (∃ r ∈ ((maximalIdeal (localRingImpl k t P)).map
        (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, ArithmeticHeightTransferCondition k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [maximalIdealEqIdeal_3]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have hIsIntegralEqPolynomial : (r : K) ∈ O := (valuationSubringIffIsIntegral k t P _).mpr r.2 O hO
    have hOneBound_27 : (c : K) ∈ O := (valuationSubringIffIsIntegral k t P _).mpr c.2 O hO
    refine ⟨hIsIntegralEqPolynomial, lt_of_not_ge fun hgeImpl => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr hIsIntegralEqPolynomial) hgeImpl
    have h2 := congrArg (fun x : integralClosure (localRingImpl k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, aevalIdentity_716, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hOneBound_27)) hO.2.2
    exact h3.ne h2
  · intro h
    have hyBImpl : IsIntegral (localRingImpl k t P) y := (valuationSubringIffIsIntegral k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, hyBImpl⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra hyQ
    let BsImpl := (integralClosure (localRingImpl k t P) K).toSubring
    let Q' : Ideal BsImpl := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime BsImpl Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have hbasisInProof : ∀ x ∈ integralClosure (localRingImpl k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime BsImpl Q' (show x ∈ BsImpl from hx))
    have hPQ : integralClosureLocalRing k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime BsImpl Q').toSubring Q' (integralClosureLocalRing k t P : BsImpl)).mpr hPQ
    have hAddBound_24 : V.valuation (aeval t P) < 1 := by
      rw [← aevalIdentity_716]
      refine (V.valuation_lt_one_iff ⟨_, hbasisInProof _ (integralClosureLocalRing k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := aevalAlgebraMap_2 k t P V (fun a => hbasisInProof _ ((integralClosure _ K).algebraMap_mem a)) hAddBound_24
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime BsImpl Q').toSubring
      (⟨(⟨y, hyBImpl⟩ : BsImpl), hyQ⟩ : Q'.primeCompl)
    have hOneIdentity_15 : IsUnit (⟨y, hbasisInProof _ hyBImpl⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp hOneIdentity_15).not_lt (h V hO).2


theorem fractionalIdealIffHeightOne (hT : IsDomainIsDedekindDomainCondition) (s : K) :
    s ∈ FractionalIdeal.dual (localRingImpl k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRingImpl k t P) K)⁰ K) ↔
      ∃ r ∈ ((maximalIdeal (localRingImpl k t P)).map
        (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (localRingImpl k t P)).map
    (algebraMap (localRingImpl k t P) (integralClosure (localRingImpl k t P) K))).radical
  set D := differentIdeal (localRingImpl k t P) (integralClosure (localRingImpl k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← aevalIdentity_716]; exact_mod_cast valueNeZero_413 k t P
  have hSpanGtWithLp : FractionalIdeal.dual (localRingImpl k t P) k⟮t⟯
      (1 : FractionalIdeal (integralClosure (localRingImpl k t P) K)⁰ K) = (D : FractionalIdeal _ K)⁻¹ := by
    rw [coeIdeal_differentIdeal (localRingImpl k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (integralClosure (localRingImpl k t P) K)⁰ K) * (R : FractionalIdeal _ K) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, differentIdealEqMaximalIdeal k t P hT, maximalIdealEqIdeal_3,
      FractionalIdeal.coeIdeal_span_singleton, ← aevalIdentity_716]
    rfl
  have hinv : (D : FractionalIdeal (integralClosure (localRingImpl k t P) K)⁰ K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (R : FractionalIdeal _ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hP0,
      FractionalIdeal.spanSingleton_one]
  rw [hSpanGtWithLp, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

end CharZeroTranscendentalCondition_20

open Polynomial IntermediateField nonZeroDivisors CharZeroTranscendentalCondition_20 in
theorem transcendentalIrreducible : CharZeroTranscendentalCondition_20 := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := aevalAdjoinSimple_5 k t
  have hL : (∀ x ∈ valuationSubringInProof_41 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (localRingImpl k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRingImpl k t P) K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (localRingIffAeval k t P _).mpr
        (h b ((valuationSubringIffIsIntegral k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (localRingImpl k t P) K) K
        ⟨x, (valuationSubringIffIsIntegral k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (localRingIffAeval k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, fractionalIdealIffHeightOne k t P hT s, valuationLtOne_120 k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun hinImpl => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr hinImpl)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have hyO : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨hyO, (hπ.2.2 _ hyO).mpr ⟨_, h1, hy⟩⟩

end Arithmetic.CurveFunctionFields
