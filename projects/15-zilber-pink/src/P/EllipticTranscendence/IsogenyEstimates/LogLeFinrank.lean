import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory

open NumberField IsDedekindDomain TensorProduct UniqueFactorizationMonoid

theorem isLocalRingZMod_4 (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    IsLocalRing (ZMod (p ^ k)) := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk hp.one_lt⟩
  have : Fact p.Prime := ⟨hp⟩
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have hunit : ∀ a : ZMod (p ^ k), π a ≠ 0 → IsUnit a := by
    intro a ha
    rw [← ZMod.natCast_zmod_val a] at ha ⊢
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at ha
    exact (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : π a = 0
  · right
    apply hunit
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (hunit a h)

theorem finrankEqR (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (ε : S) (hε : ε * ε = ε) (hNeInProof : ε ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Module.finrank R S ∧ Algebra.trace R S ε = r := by
  set f : S →ₗ[R] S := Algebra.lmul R S ε with hf
  have hidImpl : IsIdempotentElem f := by
    show f * f = f
    rw [hf, ← map_mul, hε]
  have hP : LinearMap.IsProj (LinearMap.range f) f :=
    (LinearMap.isProj_range_iff_isIdempotentElem f).2 hidImpl
  have hff : ∀ x, f (f x) = f x := fun x => by
    have := congrArg (fun g : S →ₗ[R] S => g x) hidImpl.eq
    simpa using this
  have hRangeRestrictEqLinearMap : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    exact hP.map_id x hx
  let g : S →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict _ (LinearMap.id - f) (fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hff, sub_self])
  have hLinearMapIdentity_9 : g.comp (LinearMap.ker f).subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    simp [g, LinearMap.mem_ker.1 hx]
  have hgs : Function.Surjective g := fun y => ⟨y, by
    simpa using LinearMap.congr_fun hLinearMapIdentity_9 y⟩
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective _ f.surjective_rangeRestrict
  have : Module.Finite R (LinearMap.ker f) := Module.Finite.of_surjective g hgs
  have : Module.Projective R (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype f.rangeRestrict hRangeRestrictEqLinearMap
  have : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype g hLinearMapIdentity_9
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨Module.finrank R (LinearMap.range f), ?_, Submodule.finrank_le _, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_of_free,
      Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot]
    intro h0
    apply hNeInProof
    simpa [hf] using LinearMap.congr_fun h0 1
  · rw [Algebra.trace_apply, ← hP.trace]

variable {K : Type} [Field K] [NumberField K]

theorem traceIdentity_105 (q : ℕ) (m : 𝓞 K) :
    Algebra.trace (ZMod q) (ZMod q ⊗[ℤ] 𝓞 K) ((1 : ZMod q) ⊗ₜ[ℤ] m) =
      ((Algebra.trace ℤ (𝓞 K) m : ℤ) : ZMod q) := by
  have h : Algebra.lmul (ZMod q) (ZMod q ⊗[ℤ] 𝓞 K) ((1 : ZMod q) ⊗ₜ[ℤ] m) =
      (Algebra.lmul ℤ (𝓞 K) m).baseChange (ZMod q) := by
    ext x
    simp
  rw [Algebra.trace_apply, h, LinearMap.trace_baseChange, ← Algebra.trace_apply, eq_intCast]

theorem mMemIdeal (q : ℕ) (m : 𝓞 K) (h : (1 : ZMod q) ⊗ₜ[ℤ] m = 0) :
    m ∈ Ideal.span {(q : 𝓞 K)} := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have hc : ∀ i, (q : ℤ) ∣ b.repr m i := by
    intro i
    have h1 := congrArg (fun z => (Algebra.TensorProduct.basis (ZMod q) b).repr z i) h
    simp at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  rw [← b.sum_repr m]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨d, hd⟩ := hc i
  rw [hd, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem normalizedFactorsStrictBound (p k : ℕ) (hp : p.Prime) (hk : Module.finrank ℚ K < p ^ k)
    (P : Ideal (𝓞 K)) [hSubringGtMvPolynomial : P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P <
      (normalizedFactors (Ideal.span {((p ^ k : ℕ) : 𝓞 K)})).count P := by
  classical
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have := Module.finrank_pos (R := ℚ) (M := K)
    rw [pow_zero] at hk
    omega
  set q := p ^ k with hq
  have hq0Impl : (q : 𝓞 K) ≠ 0 := by
    rw [hq]; exact_mod_cast pow_ne_zero k hp.ne_zero
  set expSymElim : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)} with hI0
  have hIdealDistinct_13 : expSymElim ≠ ⊥ := by rw [hI0, Ne, Ideal.span_singleton_eq_bot]; exact hq0Impl
  have hqPImpl : (q : 𝓞 K) ∈ P := by
    rw [hq, Nat.cast_pow]; exact Ideal.pow_mem_of_mem P hpP k (Nat.pos_of_ne_zero hk0Impl)
  have hIdealIdentity_69 : expSymElim ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hqPImpl
  obtain ⟨Q, hPQ, hIdealEqPrimePowMulCoprime⟩ := Ideal.eq_prime_pow_mul_coprime hIdealDistinct_13 P
  set j := (normalizedFactors expSymElim).count P with hj
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hIdealEqPrimePowMulCoprime
    rw [← hIdealEqPrimePowMulCoprime] at hPQ
    exact hSubringGtMvPolynomial.ne_top (by rw [← hPQ]; exact (sup_eq_left.2 hIdealIdentity_69).symm)
  obtain ⟨Q', -, hDeq⟩ := Ideal.eq_prime_pow_mul_coprime
    (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K)) P
  by_contra hgeImpl
  rw [not_lt] at hgeImpl
  have hdvd : P ^ j ∣ differentIdeal ℤ (𝓞 K) := by
    rw [hDeq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P hgeImpl) _
  have hcop : P ^ j ⊔ Q = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq] at hPQ ⊢
    exact hPQ.pow_left
  obtain ⟨u, hu, x, hx, tendstoAtTop_26⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ P ^ j ⊔ Q)
  have hxx : x * x - x ∈ expSymElim := by
    have e : x * x - x = -(u * x) := by
      have : x = 1 - u := by rw [← tendstoAtTop_26]; ring
      rw [this]; ring
    rw [e, hIdealEqPrimePowMulCoprime]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_mul hu hx)
  have hxI : x ∉ expSymElim := by
    intro h
    have h1 : (1 : 𝓞 K) ∈ P := by
      rw [← tendstoAtTop_26]
      exact P.add_mem (Ideal.pow_le_self hj0 hu) (hIdealIdentity_69 h)
    exact hSubringGtMvPolynomial.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  have : IsLocalRing (ZMod q) := isLocalRingZMod_4 p k hp hk0Impl
  set ε : ZMod q ⊗[ℤ] 𝓞 K := (1 : ZMod q) ⊗ₜ[ℤ] x with univErase_21
  have hLe_73 : ε * ε = ε := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hxx
    have h0 : (1 : ZMod q) ⊗ₜ[ℤ] (x * x - x) = 0 := by
      rw [← ht, show t * (q : 𝓞 K) = (q : ℤ) • t by rw [zsmul_eq_mul]; push_cast; ring,
        ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self,
        TensorProduct.zero_tmul]
    rw [TensorProduct.tmul_sub, sub_eq_zero] at h0
    rw [univErase_21, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h0]
  have hLeftNeZeroOfMulDistinct : ε ≠ 0 := fun h => hxI (mMemIdeal q x h)
  obtain ⟨r, hr1, hrn, hrtImpl⟩ := finrankEqR (ZMod q) _ ε hLe_73 hLeftNeZeroOfMulDistinct
  rw [Module.finrank_baseChange, NumberField.RingOfIntegers.rank] at hrn
  rw [univErase_21, traceIdentity_105] at hrtImpl
  have htrImpl : Algebra.intTrace ℤ (𝓞 K) x ∉ Ideal.span {(q : ℤ)} := by
    rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]
    intro hd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd, eq_comm, ZMod.natCast_eq_zero_iff] at hrtImpl
    have := Nat.le_of_dvd hr1 hrtImpl
    omega
  have hmapImpl : P ^ j * Q = Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hI0, ← hIdealEqPrimePowMulCoprime]
  exact not_dvd_differentIdeal_of_intTrace_not_mem ℤ (P ^ j) Q hmapImpl x hx htrImpl hdvd

theorem idealBound_31 (p : ℕ) (hp : p.Prime) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) (h : ∀ P ∈ normalizedFactors I, (p : 𝓞 K) ∈ P →
      (normalizedFactors I).count P ≤ (normalizedFactors J).count P) :
    (Ideal.absNorm I).factorization p ≤ (Ideal.absNorm J).factorization p := by
  classical
  set S := normalizedFactors I with hSdef
  set A := S.filter (fun P => (p : 𝓞 K) ∈ P) with hA
  set B := S.filter (fun P => (p : 𝓞 K) ∉ P) with hB
  have hIeq : I = A.prod * B.prod := by
    rw [← Multiset.prod_add, hA, hB, Multiset.filter_add_not, hSdef,
      Ideal.prod_normalizedFactors_eq_self hI]
  have dependsOnInProof_17 : A.prod ∣ J := by
    rw [← Ideal.prod_normalizedFactors_eq_self hJImpl]
    apply Multiset.prod_dvd_prod_of_le
    rw [Multiset.le_iff_count]
    intro P
    by_cases hP : P ∈ A
    · obtain ⟨errInProof_14, hpP⟩ := Multiset.mem_filter.1 hP
      rw [hA, Multiset.count_filter_of_pos (p := fun Q => (p : 𝓞 K) ∈ Q) (a := P) hpP]
      exact h P errInProof_14 hpP
    · rw [Multiset.count_eq_zero.2 hP]
      exact Nat.zero_le _
  have hBLtP : ¬ p ∣ Ideal.absNorm B.prod := by
    rw [map_multiset_prod]
    intro hd
    obtain ⟨a, ha, hpa⟩ := (Nat.prime_iff.1 hp).exists_mem_multiset_dvd hd
    obtain ⟨P, logHeightInProof_8, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨errInProof_14, hpP⟩ := Multiset.mem_filter.1 logHeightInProof_8
    have hPprime : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P errInProof_14)
    have hP0 : P ≠ ⊥ := by
      have := (irreducible_of_normalized_factor P errInProof_14).ne_zero
      rwa [Ideal.zero_eq_bot] at this
    have hPmax : P.IsMaximal := hPprime.isMaximal hP0
    obtain ⟨Q, isMaximalInProof_12, hAevalEqZero_3, hQP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm
      (Nat.prime_iff_prime_int.1 hp) P (by exact_mod_cast hpa)
    have hPQ : P = Q := hPmax.eq_of_le isMaximalInProof_12.ne_top (Ideal.le_of_dvd hQP)
    apply hpP
    have h1 : (p : ℤ) ∈ Q.under ℤ := by rw [hAevalEqZero_3]; exact Ideal.mem_span_singleton_self _
    rw [hPQ]
    rw [Ideal.under_def, Ideal.mem_comap] at h1
    simpa using h1
  have hN : Ideal.absNorm I = Ideal.absNorm A.prod * Ideal.absNorm B.prod := by
    rw [← map_mul, ← hIeq]
  have hI0 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hJ0Impl : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [hN] at hI0 ⊢
  have hA0Impl : Ideal.absNorm A.prod ≠ 0 := left_ne_zero_of_mul hI0
  have hB0 : Ideal.absNorm B.prod ≠ 0 := right_ne_zero_of_mul hI0
  rw [Nat.factorization_mul hA0Impl hB0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hBLtP, add_zero]
  exact (Nat.factorization_le_iff_dvd hA0Impl hJ0Impl).2 (map_dvd Ideal.absNorm dependsOnInProof_17) p

theorem discrLeFinrank_3 (p : ℕ) (hp : p.Prime) :
    (discr K).natAbs.factorization p ≤ Module.finrank ℚ K ^ 2 := by
  classical
  set n := Module.finrank ℚ K with hn
  have hk : n < p ^ n := Nat.lt_pow_self hp.one_lt
  have hq0Impl : (((p ^ n : ℕ) : 𝓞 K)) ≠ 0 := by exact_mod_cast pow_ne_zero n hp.ne_zero
  have hS0 : Ideal.span {((p ^ n : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hq0Impl
  have hnorm : (Ideal.absNorm (Ideal.span {((p ^ n : ℕ) : 𝓞 K)})).factorization p = n * n := by
    rw [Ideal.absNorm_span_singleton,
      show ((p ^ n : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) ((p ^ n : ℕ) : ℤ) by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow,
      Int.natAbs_natCast, ← pow_mul, Nat.factorization_pow, Finsupp.smul_apply,
      hp.factorization_self, smul_eq_mul, mul_one]
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K), sq, ← hnorm]
  refine idealBound_31 p hp _ _ differentIdeal_ne_bot hS0 fun P hP hpP => ?_
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
  have hP0 : P ≠ ⊥ := by
    have := (irreducible_of_normalized_factor P hP).ne_zero
    rwa [Ideal.zero_eq_bot] at this
  have : P.IsMaximal := hPprime.isMaximal hP0
  exact (normalizedFactorsStrictBound p n hp hk P hpP).le

theorem logLeFinrank_7 (F : Type) [Field F] [NumberField F] (lam : F) :
    Real.log |(discr (intermediateFieldInProof_16 lam) : ℝ)| ≤
      (Module.finrank ℚ (intermediateFieldInProof_16 lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (intermediateFieldInProof_16 lam)).natAbs.primeFactors, Real.log p := by
  set d := discr (intermediateFieldInProof_16 lam) with hd
  have habs : |(d : ℝ)| = ((d.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 : (d.natAbs.factorization p : ℝ) ≤ (Module.finrank ℚ (intermediateFieldInProof_16 lam) : ℝ) ^ 2 := by
    exact_mod_cast discrLeFinrank_3 (K := intermediateFieldInProof_16 lam) p hpp
  exact mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg p)

end IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory
