module
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain AbcStatement Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem heightOneSpectrumEqAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  have hmapImpl : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  refine (Ideal.finite_factors hmapImpl).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hw]

omit [NumberField F] in
private theorem heightOneSpectrumEqAsIdeal_3 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  refine (S.finite_toSet.biUnion fun v _ => heightOneSpectrumEqAsIdeal (L := L) v).subset fun w hw => ?_
  obtain ⟨v, hvImpl, h⟩ := hw
  exact Set.mem_biUnion hvImpl h

private noncomputable def comapAlgebraMap (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot

private theorem algebraMapEqValuation (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    w.valuation L (algebraMap F L x) =
      (comapAlgebraMap (F := F) w).valuation F x ^ (comapAlgebraMap (F := F) w).asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver (comapAlgebraMap (F := F) w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (comapAlgebraMap w) w x).symm

private theorem logBound_32 (T : Finset (HeightOneSpectrum (𝓞 L)))
    (v : HeightOneSpectrum (𝓞 F))
    (hT : ∀ w ∈ T, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [← Finset.prod_image (f := fun I => I) fun a _ b _ h => HeightOneSpectrum.ext h]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.prime
    · simp only [Finset.mem_image]
      rintro _ ⟨w, hw, rfl⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hT w hw]
  have hpos : ∀ w ∈ T, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hle : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal ^ finrank F L := by
    refine Nat.le_of_dvd
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _) ?_
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_prod, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at this
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

open Classical in
noncomputable def heightOneSpectrum_11 (L : Type) [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  if h : {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite then h.toFinset else ∅

omit [NumberField F] in
theorem asIdealIff_5 {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ heightOneSpectrum_11 L S ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  simp [heightOneSpectrum_11, heightOneSpectrumEqAsIdeal_3 S]

omit [NumberField F] in
private theorem sNotMem_3 {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ heightOneSpectrum_11 L S) : comapAlgebraMap w ∉ S :=
  fun h => hw (asIdealIff_5.mpr ⟨comapAlgebraMap w, h, rfl⟩)

theorem logIdealBound_2 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    logIdeal_2 (heightOneSpectrum_11 L S) ≤ logIdeal_2 S := by
  classical
  have key : ∑ w ∈ heightOneSpectrum_11 L S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    have hmaps : ∀ w ∈ heightOneSpectrum_11 L S,
        w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) ∈ S.image (·.asIdeal) := by
      intro w hw
      obtain ⟨v, hvImpl, h⟩ := asIdealIff_5.mp hw
      exact Finset.mem_image.mpr ⟨v, hvImpl, h.symm⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    exact Finset.sum_le_sum fun v _ =>
      logBound_32 _ v fun w hw => (Finset.mem_filter.mp hw).2
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hSubmoduleLeM : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hL : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← finrank_mul_finrank ℚ F L]
    push_cast
    rfl
  unfold logIdeal_2
  rw [hL, div_le_div_iff₀ (mul_pos hF hSubmoduleLeM) hF]
  nlinarith [key]

theorem ValuationCondition_5.valuationConditionAlgebraMap_2 {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : ValuationCondition_5 S x) : ValuationCondition_5 (heightOneSpectrum_11 L S) (algebraMap F L x) := by
  intro w hw
  rw [algebraMapEqValuation]
  exact pow_le_one₀ zero_le (h _ (sNotMem_3 hw))

theorem ValuationCondition_11.valuationConditionAlgebraMap_2 {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : ValuationCondition_11 S x) : ValuationCondition_11 (heightOneSpectrum_11 L S) (algebraMap F L x) := by
  refine ⟨(map_ne_zero _).mpr h.1, fun w hw => ?_⟩
  rw [algebraMapEqValuation, h.2 _ (sNotMem_3 hw), one_pow]

theorem ValuationCondition_10.valuationConditionAlgebraMap_2 {S : Finset (HeightOneSpectrum (𝓞 F))} {r : ℕ} {x : F}
    (h : ValuationCondition_10 S r x) : ValuationCondition_10 (heightOneSpectrum_11 L S) r (algebraMap F L x) := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := h _ (sNotMem_3 hw)
  refine ⟨Algebra.algebraMap F L y, (map_ne_zero _).mpr hy0, ?_⟩
  rw [← map_pow, ← map_div₀, algebraMapEqValuation, hy, one_pow]

end Corollaries
