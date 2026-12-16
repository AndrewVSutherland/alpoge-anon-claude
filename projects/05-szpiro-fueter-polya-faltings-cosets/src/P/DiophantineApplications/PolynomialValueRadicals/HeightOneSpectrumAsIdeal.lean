module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

theorem heightOneSpectrumAsIdeal : NumberFieldHeightOneSpectrum_30 := by
  intro F _ _ n hn
  set s : Set (HeightOneSpectrum (𝓞 F)) := {v | (n : 𝓞 F) ∈ v.asIdeal}
  have hI : Ideal.span {(n : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hs : s.Finite := by
    refine (Ideal.finite_factors hI).subset fun v hvImpl => ?_
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hvImpl)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  change (∑ᶠ v ∈ s, log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤ log n
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, div_le_iff₀ hd]
  have hNeInProof : ∀ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod hNeInProof, mul_comm, ← Real.log_pow]
  have hle : Ideal.span {(n : 𝓞 F)} ≤ ∏ v ∈ hs.toFinset, v.asIdeal := by
    refine Ideal.le_of_dvd (Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v hvImpl => ?_)
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        ((Set.Finite.mem_toFinset hs).mp hvImpl))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdvd
  have hpos : 0 < n ^ finrank ℚ F := pow_pos (Nat.pos_of_ne_zero hn) _
  have hToFinsetEqBy : (0 : ℝ) < ∏ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal : ℝ) := by
    refine Finset.prod_pos fun v hvImpl => ?_
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (hNeInProof v hvImpl).symm
  apply Real.log_le_log hToFinsetEqBy
  exact_mod_cast Nat.le_of_dvd hpos hdvd

end Corollaries
