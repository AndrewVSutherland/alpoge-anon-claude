import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma algebraMapLeOne_6 (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r

private lemma oneBound_212 (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := algebraMapLeOne_6 v t
  rwa [← h, map_mul, hs1, mul_one] at ht

private lemma idealEqAsIdeal (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have hme : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hme)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)

theorem isFractionRingDivSurjective_2 : NumberFieldFinitePlaceCondition_16 := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have isHomogeneousGt : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set submoduleInProof_12 := FinitePlace.maximalIdeal w with hMvPolynomialEqZero_2
  have hmax : submoduleInProof_12.asIdeal.IsMaximal := submoduleInProof_12.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := idealEqAsIdeal submoduleInProof_12.asIdeal hmax.ne_top hm
  have hsup : I ⊔ submoduleInProof_12.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have hLeTransIdentity_33 : I ⊔ submoduleInProof_12.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ submoduleInProof_12.asIdeal ^ e by rw [hLeTransIdentity_33]; trivial)
  have hmul : ∀ q ∈ submoduleInProof_12.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have hDegreeOfNeZero : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hDegreeOfNeZero
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, hHomogeneousIdentity⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine oneBound_212 w (s := i) (t := t * y) hHomogeneousIdentity ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v hvImpl
    have hnle : ¬ submoduleInProof_12.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply hvImpl
      rw [← FinitePlace.maximalIdeal_inj, ← hMvPolynomialEqZero_2]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine oneBound_212 v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'

end Arithmetic.FixedDegree
