import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private noncomputable def logLeFinrank (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)

private theorem fractionalIdealIdentity (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeFinrank v (x * y) = logLeFinrank v x + logLeFinrank v y := by
  unfold logLeFinrank
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private theorem algebraMapEqAssociates (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : logLeFinrank v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]

private theorem algebraMapEqZero_37 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : logLeFinrank v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [algebraMapEqAssociates v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this

private theorem isMaximalBound_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (hJImpl : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJImpl
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, hMLeIntermediateField⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have hpmImpl : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, hpmImpl, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, comapAlgebraMap_11, fixInProof_2⟩ := hMLeIntermediateField h
        exact ⟨Q, hQ, comapAlgebraMap_11, le_trans Ideal.mul_le_right fixInProof_2⟩

private theorem powEqMul_35 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    logLeFinrank v ((x ^ n : Kˣ) : K) = n * logLeFinrank v (x : K) := by
  unfold logLeFinrank
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring

private theorem isMaximalMembership_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := isMaximalBound_2 (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩

omit [IsGalois K M] in
private theorem normEqAlgebraMap (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm

private theorem asIdealDvdNorm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ logLeFinrank v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have hz0Impl : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hzMImpl : algebraMap (𝓞 M) M z ≠ 0 := by simpa using hz0Impl
  have hAlgebraMapIdentity_242 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_242
    exact mul_ne_zero y.ne_zero hzMImpl hAlgebraMapIdentity_242
  have hN := congrArg (Algebra.norm K) hAlgebraMapIdentity_242
  rw [map_mul, normEqAlgebraMap, normEqAlgebraMap] at hN
  have hc := fractionalIdealIdentity v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← normEqAlgebraMap]; exact Algebra.norm_ne_zero_iff.2 hzMImpl)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := isMaximalMembership_2 (M := M) v hx0
  obtain ⟨prodEqMul, hm2Impl, -⟩ := isMaximalMembership_2 (M := M) v hz0Impl
  rw [hm1, hm2Impl] at hc
  exact ⟨m1 - prodEqMul, by linarith⟩

private theorem bMemSubgroup_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : logLeFinrank v (b : K) = 0) : b ∈ subgroupInProof_20 K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have hAlgebraMapIdentity_191 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_191
    exact mul_ne_zero b.ne_zero hIsIntegralIdentity hAlgebraMapIdentity_191
  have hc := fractionalIdealIdentity v b.ne_zero hIsIntegralIdentity
  rw [hAlgebraMapIdentity_191, hb, zero_add, algebraMapEqAssociates v hx0, algebraMapEqAssociates v hy0, Nat.cast_inj] at hc
  have hvalImpl : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) hAlgebraMapIdentity_191
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) hvalImpl.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      hvalImpl, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (powIff v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩


theorem subgroupIffAsIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ subgroupInProof_20 K v.asIdeal 0 ⊔ subgroupInProof_48 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (powIff v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : logLeFinrank v (x : K) = 0 := by
      have := fractionalIdealIdentity v x.ne_zero hsK
      rw [hrs, algebraMapEqZero_37 v hr, algebraMapEqZero_37 v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ logLeFinrank v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, fractionalIdealIdentity v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact asIdealDvdNorm v y
  · rintro ⟨j, hj⟩
    change logLeFinrank v (a : K) = _ at hj
    obtain ⟨Q, isMaximalInProof_12, comapAlgebraMap_11⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have hAevalGtElim : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have hQ1Impl : Q ≠ ⊤ := isMaximalInProof_12.ne_top
    obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q hAevalGtElim hQ1Impl 1
    rw [pow_one] at primrecSuccPolynomial
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have hAddLeS : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨isMaximalInProof_12.isPrime, comapAlgebraMap_11⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have hPowIdentity_656 : α - π ∈ Q ^ 2 := by simpa using hα Q hAddLeS
    have hFinsuppIdentity_3 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero hPowIdentity_656
      simpa using Q.add_mem this primrecSuccPolynomial
    have hPowEqBy_757 : α ∉ Q ^ 2 := by
      intro h
      apply hAsIdealNotMem
      simpa using (Q ^ 2).sub_mem h hPowIdentity_656
    have hIdealIdentity_33 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hPowEqBy_757 (Q ^ 2).zero_mem
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 hFinsuppIdentity_3)
    have hJ0Impl : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
      exact hα0 hJImpl
    obtain ⟨m, hm, hMLeIntermediateField⟩ := isMaximalBound_2 (M := M) v J hJ0Impl
    have hm0 : m = 0 := by
      by_contra hNeInProof
      obtain ⟨Q', hMvPolynomialIdentity_31, hQInProof_4, hPowIdentity_390⟩ := hMLeIntermediateField hNeInProof
      have hByIdentity_134 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨hMvPolynomialIdentity_31.isPrime, hQInProof_4⟩
      by_cases hAddBound_19 : Q' = Q
      · subst hAddBound_19
        apply hPowEqBy_757
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [hJImpl, pow_two]; exact Ideal.mul_mono_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply hIdealIdentity_33 Q' hByIdentity_134 hAddBound_19
        have : Ideal.span {α} ≤ Q' := by
          rw [hJImpl]; exact le_trans Ideal.mul_le_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have hValueEqZero_28 : logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold logLeFinrank
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hAevalGtElim
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hJ0Impl
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, hJImpl, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have hMMembership : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) hMMembership
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have hnuImpl : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      normEqAlgebraMap α
    have hSubgroupIdentity_21 : nu ∈ subgroupInProof_48 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : logLeFinrank v (b : K) = 0 := by
      have h1 := fractionalIdealIdentity v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, powEqMul_35, hnuImpl, hValueEqZero_28] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (bMemSubgroup_2 v b hb) (Subgroup.zpow_mem _ hSubgroupIdentity_21 j)

end NormIndex

end ArtinReciprocity

end DeductionImpl
