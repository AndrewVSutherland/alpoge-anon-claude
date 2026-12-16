module
public import P.EffectiveVojtaInequality.HeightBounds.SuccLastCastSucc

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open NumberField IsDedekindDomain MvPolynomial AbcStatement

noncomputable def ringOfIntegersEquivInProof : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem iffIdealMemMapIffOfSurjective_2 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    ringOfIntegersEquivInProof x ∈ I.map ringOfIntegersEquivInProof ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective ringOfIntegersEquivInProof ringOfIntegersEquivInProof.surjective).1 h
    exact ringOfIntegersEquivInProof.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ringOfIntegersEquivInProof

theorem idealIdentity_103 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ringOfIntegersEquivInProof) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ringOfIntegersEquivInProof) ringOfIntegersEquivInProof rfl).toEquiv

theorem idealIdentity_104 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ringOfIntegersEquivInProof := by
  rw [idealIdentity_103]
  exact Int.ideal_span_absNorm_eq_self _

theorem idealIff_18 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, idealIdentity_104, ← iffIdealMemMapIffOfSurjective_2, map_intCast, Int.cast_id]

theorem idealAbsNorm_15 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJImpl : (v.asIdeal.map ringOfIntegersEquivInProof).IsPrime := Ideal.map_isPrime_of_equiv ringOfIntegersEquivInProof
  rw [← idealIdentity_104] at hJImpl
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJImpl)

theorem valuationIffIdeal (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← idealIff_18, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem injectiveGtIdeal_2 : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ringOfIntegersEquivInProof = w.asIdeal.map ringOfIntegersEquivInProof := by
    rw [← idealIdentity_104, ← idealIdentity_104, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iffIdealMemMapIffOfSurjective_2, h', iffIdealMemMapIffOfSurjective_2]

variable {k : ℕ}

theorem idealMemNatAbs (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hvImpl : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvPolynomialInProof_399 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have hprodImpl : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have honeImpl : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((valuationIffIdeal v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := hvImpl 0
    simp only [mvPolynomialInProof_399, map_prod, aeval_X, map_div₀, honeImpl, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨idealAbsNorm_15 v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hprodImpl⟩

theorem pairInProof_14 (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (pairInProof_5 k).heightOneSpectrumValuation (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (naturalRadical (∏ j, a j).natAbs) := by
  unfold Pair.heightOneSpectrumValuation
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvPolynomialInProof_399 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, hvImpl, rfl⟩
    exact idealMemNatAbs a ha v hvImpl
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    injectiveGtIdeal_2.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (naturalRadical (∏ j, a j).natAbs : ℝ) := by
        rw [naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end Arithmetic.V.LastSumUnivCastSuccTheory
