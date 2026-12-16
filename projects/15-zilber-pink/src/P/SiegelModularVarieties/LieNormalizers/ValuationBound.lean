import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory

open NumberField

namespace P

theorem isLocalRingZMod_3 (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    IsLocalRing (ZMod (p ^ k)) := by
  haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : p ∣ a.val
  · right
    have hnil : IsNilpotent a := by
      refine ⟨k, ?_⟩
      rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd h k
    exact hnil.isUnit_one_sub
  · left
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm

theorem eEqZero_5 {S : Type*} [CommRing S] [IsLocalRing S] [Finite S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card ι → (n : S) ≠ 0)
    (E : Matrix ι ι S) (hE : E * E = E) (htrImpl : E.trace = 0) : E = 0 := by
  set f : (ι → S) →ₗ[S] (ι → S) := Matrix.toLin' E with hf
  have hChartIdentity : IsIdempotentElem f := by
    show f * f = f
    rw [hf, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE]
  have hkerImpl : ∀ v, ((LinearMap.id : (ι → S) →ₗ[S] (ι → S)) - f) v ∈ LinearMap.ker f := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      ← Module.End.mul_apply, hChartIdentity.eq, sub_self]
  haveI : Module.Projective S (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype f.rangeRestrict
      (LinearMap.ext fun v => Subtype.ext (by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
        change f v.1 = v.1
        rw [← hw, ← Module.End.mul_apply, hChartIdentity.eq]))
  haveI : Module.Projective S (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype
      (((LinearMap.id : (ι → S) →ₗ[S] (ι → S)) - f).codRestrict (LinearMap.ker f) hkerImpl)
      (LinearMap.ext fun v => Subtype.ext (by
        change v.1 - f v.1 = v.1
        rw [LinearMap.mem_ker.mp v.2, sub_zero]))
  haveI : Module.Free S (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Free S (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  have ringKrullDimInProof : LinearMap.trace S _ f = (Module.finrank S (LinearMap.range f) : S) :=
    (LinearMap.IsIdempotentElem.isProj_range f hChartIdentity).trace
  have hLinearMapEqTrace : LinearMap.trace S _ f = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace S (Pi.basisFun S ι), LinearMap.toMatrix_eq_toMatrix',
      hf, LinearMap.toMatrix'_toLin']
  have hn : Module.finrank S (LinearMap.range f) = 0 := by
    by_contra hNeInProof
    have hle : Module.finrank S (LinearMap.range f) ≤ Fintype.card ι :=
      (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card S).le
    exact hchar _ (Nat.pos_of_ne_zero hNeInProof) hle (ringKrullDimInProof ▸ hLinearMapEqTrace ▸ htrImpl)
  have hfz : f = 0 := by
    rw [Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot,
      LinearMap.range_eq_bot] at hn
    exact hn
  have algebraMapInProof_166 : E = LinearMap.toMatrix' f := by rw [hf, LinearMap.toMatrix'_toLin']
  rw [algebraMapInProof_166, hfz, map_zero]

theorem powDvdTrace {B : Type*} [CommRing B] [Module.Free ℤ B] [Module.Finite ℤ B]
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hn : Module.finrank ℤ B < p ^ k)
    (x : B) (hxx : (p : B) ^ k ∣ x * x - x) (hx : ¬ (p : B) ^ k ∣ x) :
    ¬ ((p : ℤ) ^ k ∣ Algebra.trace ℤ B x) := by
  intro hdvd
  classical
  haveI := isLocalRingZMod_3 p k hp hk
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let b := Module.Free.chooseBasis ℤ B
  let φ : ℤ →+* ZMod (p ^ k) := Int.castRingHom _
  let X := Algebra.leftMulMatrix b x
  let E := φ.mapMatrix X
  obtain ⟨y, hy⟩ := hxx
  have hq : φ ((p : ℤ) ^ k) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have ecInProof_2 : X * X - X = ((p : ℤ) ^ k) • Algebra.leftMulMatrix b y := by
    have hy' : x * x - x = ((p : ℤ) ^ k) • y := by
      rw [hy, zsmul_eq_mul]; push_cast; ring
    simp only [X]
    rw [← map_mul, ← map_sub, hy', map_zsmul]
  have hEE : E * E = E := by
    have h0 : φ.mapMatrix (X * X - X) = 0 := by
      rw [ecInProof_2]; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_mul, hq, zero_mul, Matrix.zero_apply]
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hTraceIdentity_7 : E.trace = 0 := by
    have h1 : Algebra.trace ℤ B x = X.trace := Algebra.trace_eq_matrix_trace b x
    rw [h1] at hdvd
    have h2 : φ X.trace = E.trace := by
      simp only [E, Matrix.trace, RingHom.mapMatrix_apply, Matrix.diag_apply, Matrix.map_apply,
        map_sum]
    rw [← h2]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, map_mul, hq, zero_mul]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ B) = Module.finrank ℤ B :=
    (Module.finrank_eq_card_chooseBasisIndex ℤ B).symm
  have hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card (Module.Free.ChooseBasisIndex ℤ B) →
      (n : ZMod (p ^ k)) ≠ 0 := by
    intro n hn0Impl hnle h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h3 := Nat.le_of_dvd hn0Impl h
    rw [hcard] at hnle
    exact absurd (lt_of_le_of_lt h3 (lt_of_le_of_lt hnle hn)) (lt_irrefl _)
  have hE0 : E = 0 := eEqZero_5 hchar E hEE hTraceIdentity_7
  apply hx
  have hNormLeX : ∀ i j, (p : ℤ) ^ k ∣ X i j := by
    intro i j
    have h4 := congrArg (fun M => M i j) hE0
    simp only [E, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, φ,
      eq_intCast] at h4
    have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
    simpa [Nat.cast_pow] using h5
  have hrepr : ∀ i, ∃ c : ℤ, b.repr x i = (p : ℤ) ^ k * c := by
    intro i
    have h6Impl := Algebra.leftMulMatrix_mulVec_repr b x 1
    rw [mul_one] at h6Impl
    rw [← h6Impl, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hNormLeX i j) _
  choose c hc using hrepr
  refine ⟨∑ i, c i • b i, ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, mul_smul, zsmul_eq_mul]
  push_cast
  ring

theorem primeMemIdeal {K : Type*} [Field K] [NumberField K] (PrImpl : Ideal (𝓞 K))
    (primeInProof_32 : Prime PrImpl) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ PrImpl ∧ p ∣ Ideal.absNorm PrImpl := by
  classical
  have hNeZeroDistinct : PrImpl ≠ ⊥ := primeInProof_32.ne_zero
  have hPprime : PrImpl.IsPrime := (Ideal.prime_iff_isPrime hNeZeroDistinct).mp primeInProof_32
  have hN : Ideal.absNorm PrImpl ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hNeZeroDistinct
  have hmem : ((Ideal.absNorm PrImpl : ℕ) : 𝓞 K) ∈ PrImpl := Ideal.absNorm_mem PrImpl
  rw [← Nat.prod_factorization_pow_eq_self hN, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨q, hq, hMaximalIdealIdentity⟩ := (Ideal.IsPrime.prod_mem_iff (p := PrImpl)).mp hmem
  rw [Nat.cast_pow] at hMaximalIdealIdentity
  have hq' : q ∈ (Ideal.absNorm PrImpl).primeFactors := by rwa [← Nat.support_factorization]
  exact ⟨q, Nat.prime_of_mem_primeFactors hq', hPprime.mem_of_pow_mem _ hMaximalIdealIdentity,
    Nat.dvd_of_mem_primeFactors hq'⟩

theorem normalizedFactorsStrictBound {K : Type*} [Field K] [NumberField K]
    (PrImpl : Ideal (𝓞 K)) (primeInProof_32 : Prime PrImpl) (p : ℕ) (hp : p.Prime) (hpP : (p : 𝓞 K) ∈ PrImpl) :
    ∃ e : ℕ, 0 < e ∧ PrImpl ^ e ∣ Ideal.span {(p : 𝓞 K)} ∧
      ¬ PrImpl ^ (e * Module.finrank ℚ K) ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  set d := Module.finrank ℚ K with hSubEqD
  have hd : 0 < d := Module.finrank_pos
  have hNeZeroDistinct : PrImpl ≠ ⊥ := primeInProof_32.ne_zero
  have hPprime : PrImpl.IsPrime := (Ideal.prime_iff_isPrime hNeZeroDistinct).mp primeInProof_32
  have hPmax : PrImpl.IsMaximal := hPprime.isMaximal hNeZeroDistinct
  have hI0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  obtain ⟨Q, hPQ, hfac⟩ := Ideal.eq_prime_pow_mul_coprime hI0 PrImpl
  set e := Multiset.count PrImpl
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})) with he
  have hplImpl : Ideal.span {(p : 𝓞 K)} ≤ PrImpl :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hfac
      have hQ : Q ≤ PrImpl := by rw [← hfac]; exact hplImpl
      exact hPprime.ne_top (eq_top_iff.mpr (by rw [← hPQ]; exact sup_le le_rfl hQ))
    · exact h
  refine ⟨e, he0, ⟨Q, hfac⟩, ?_⟩
  have hcop : IsCoprime (PrImpl ^ (e * d)) (Q ^ d) :=
    (Ideal.isCoprime_iff_sup_eq.mpr hPQ).pow
  obtain ⟨a, ha, x, hx, hax⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have hprodImpl : PrImpl ^ (e * d) * Q ^ d =
      Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ) ^ d}) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, pow_mul, ← mul_pow, ← hfac,
      Ideal.span_singleton_pow]
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (PrImpl ^ (e * d)) (Q ^ d) hprodImpl x hx ?_
  rw [Ideal.mem_span_singleton, Algebra.intTrace_eq_trace]
  refine powDvdTrace p d hp hd ?_ x ?_ ?_
  · rw [NumberField.RingOfIntegers.rank]
    exact Nat.lt_pow_self hp.one_lt
  · have hmem : x * a ∈ PrImpl ^ (e * d) * Q ^ d := by
      rw [mul_comm x a]; exact Ideal.mul_mem_mul ha hx
    rw [hprodImpl, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow,
      map_natCast] at hmem
    have ha' : a = 1 - x := by rw [← hax]; ring
    have hxx : x * x - x = -(x * a) := by rw [ha']; ring
    rw [hxx]
    exact (dvd_neg).mpr hmem
  · intro hdx
    have hxP : x ∈ PrImpl := by
      obtain ⟨c, hc⟩ := hdx
      rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpP _ hd)
    have hAsIdealIffValuation : a ∈ PrImpl := Ideal.pow_le_self (Nat.mul_pos he0 hd).ne' ha
    exact hPprime.ne_top ((Ideal.eq_top_iff_one _).mpr (hax ▸ PrImpl.add_mem hAsIdealIffValuation hxP))

theorem logLeFinrank_2 (K : Type*) [Field K] [NumberField K] :
    Real.log |((NumberField.discr K : ℤ) : ℝ)| ≤
      (Module.finrank ℚ K : ℝ) ^ 2 *
        ∑ p ∈ (NumberField.discr K).natAbs.primeFactors, Real.log (p : ℝ) := by
  classical
  set d := Module.finrank ℚ K with hSubEqD
  set m : ℕ := ∏ p ∈ (NumberField.discr K).natAbs.primeFactors, p with hm
  have hD0 : (NumberField.discr K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hdivImpl : differentIdeal ℤ (𝓞 K) ∣ Ideal.span {((m : 𝓞 K)) ^ d} := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
    intro PrImpl primeInProof_32
    by_cases hNatDegreeLeN : PrImpl ∣ differentIdeal ℤ (𝓞 K)
    · obtain ⟨p, hp, hpP, coprimeCard⟩ := primeMemIdeal PrImpl primeInProof_32
      obtain ⟨e, _, hEqnEqBy, hnd⟩ := normalizedFactorsStrictBound PrImpl primeInProof_32 p hp hpP
      have hpD : p ∣ (NumberField.discr K).natAbs := by
        rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
        exact coprimeCard.trans (map_dvd Ideal.absNorm hNatDegreeLeN)
      have hpmImpl : p ∣ m := Finset.dvd_prod_of_mem (fun q : ℕ => q)
        (Nat.mem_primeFactors.mpr ⟨hp, hpD, hD0⟩)
      have hJImpl : PrImpl ^ (e * d) ∣ Ideal.span {((m : 𝓞 K)) ^ d} := by
        rw [pow_mul]
        refine (pow_dvd_pow_of_dvd hEqnEqBy d).trans ?_
        rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow_of_dvd (Nat.cast_dvd_cast hpmImpl) d
      exact (emultiplicity_lt_iff_not_dvd.mpr hnd).le.trans (le_emultiplicity_of_pow_dvd hJImpl)
    · rw [emultiplicity_eq_zero.mpr hNatDegreeLeN]; exact zero_le
  have hnorm : (NumberField.discr K).natAbs ∣ m ^ (d * d) := by
    have h1 := map_dvd Ideal.absNorm hdivImpl
    rw [NumberField.absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_singleton] at h1
    have h2 : ((m : 𝓞 K)) ^ d = algebraMap ℤ (𝓞 K) ((m : ℤ) ^ d) := by simp
    rw [h2, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank] at h1
    have h3 : (((m : ℤ) ^ d) ^ d).natAbs = m ^ (d * d) := by
      rw [← pow_mul, Int.natAbs_pow]; simp
    rwa [h3] at h1
  have hm0 : 0 < m := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle : (NumberField.discr K).natAbs ≤ m ^ (d * d) := Nat.le_of_dvd (pow_pos hm0 _) hnorm
  have habs : |((NumberField.discr K : ℤ) : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  have hpos : (0 : ℝ) < (NumberField.discr K).natAbs := by
    exact_mod_cast Nat.pos_of_ne_zero hD0
  calc Real.log ((NumberField.discr K).natAbs : ℝ)
      ≤ Real.log ((m : ℝ) ^ (d * d)) := Real.log_le_log hpos (by exact_mod_cast hle)
    _ = (d : ℝ) ^ 2 * Real.log m := by rw [Real.log_pow]; push_cast; ring
    _ = (d : ℝ) ^ 2 * ∑ p ∈ (NumberField.discr K).natAbs.primeFactors, Real.log (p : ℝ) := by
        rw [hm, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end P

end SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory

theorem SiegelModularVarieties.hPowIdentity_8.valuationBound_5 : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed := ⟨2, fun k _ _ => SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory.P.logLeFinrank_2 k⟩
