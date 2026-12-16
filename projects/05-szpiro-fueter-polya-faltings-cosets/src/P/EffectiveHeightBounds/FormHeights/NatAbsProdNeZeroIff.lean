module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth2
public import P.EffectiveVojtaInequality.HeightBounds.FinitePlaceEquivHeightOneSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private lemma primeIff_6 (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [Arithmetic.V.UltrafilterLogDerivatives.elimPadicNorm, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]

private lemma finiteNormEqOne_4 {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : finiteNorm v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, hvImpl⟩ := primeIff_6 v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((hvImpl _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => oneBound_154 v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h

private lemma oneIdentity_317 (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), idealAbsNorm T = (primeFactorsInProof m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold idealAbsNorm primeFactorsInProof
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v hvImpl k hdivImpl
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [Arithmetic.V.UltrafilterLogDerivatives.elimPadicNorm, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply hvImpl
      have hn : (e v : ℕ) ∣ m := hdivImpl _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp

private lemma logNonneg_90 (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

theorem natAbsProdNeZeroIff : UnivGcdCondition_7 := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (a i : ℚ)) ^ w.mult = arithmeticRoth_4 a := fun w => by
      rw [multEqOne_2, pow_one, infiniteNormIdentity_2]
    unfold affineHeight relativeLogHeight
    rw [finprod_congr fun v => finiteNormEqOne_4 v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      cardEqOne, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  · obtain ⟨T, hT, hout⟩ := oneIdentity_317 _ hm0
    have honeImpl : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v hvImpl j =>
      hout v hvImpl (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v hvImpl
      by_contra hvT
      apply hvImpl
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [honeImpl v hvT i, honeImpl v hvT j]
    unfold logRadical
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, logNonneg_90 v]
      _ = Real.log (idealAbsNorm T) := by
          unfold idealAbsNorm
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (primeFactorsInProof (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < primeFactorsInProof (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i

end Arithmetic.Roth.Subspace
