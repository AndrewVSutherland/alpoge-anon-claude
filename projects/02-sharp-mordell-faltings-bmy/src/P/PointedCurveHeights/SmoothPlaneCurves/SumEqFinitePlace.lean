import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.FinsumSetCoeEqFinsumMemOneLeZpowTheory

private lemma idealIdentity_40 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {D : F} (hD : D ≠ 0) :
    ∃ k : ℤ, w D = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hD)]
  exact ⟨_, by rw [NNReal.coe_zpow]; rfl⟩

private lemma algebraMapEqMaximalIdeal {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (hvImpl : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w}) (D : F) :
    v (algebraMap F E D) = w D ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨w', hw', hvw⟩ := hvImpl
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨hvw.symm⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal v.maximalIdeal D
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v := by
    rw [Equiv.symm_apply_eq]; rfl
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e1, e2] at h
  exact h


theorem logEqFinrank_5 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (D : F) :
    ∑ᶠ v ∈ CoversAndRothBounds.aevalEqZero_3 E {w}, Real.log (v (algebraMap F E D)) = finrank F E * Real.log (w D) := by
  set p := w.maximalIdeal.asIdeal
  let h : Ideal (𝓞 E) → ℝ := fun q => ((q.ramificationIdx (𝓞 F) * q.inertiaDeg (𝓞 F) : ℕ) : ℝ) * Real.log (w D)
  have step1Impl : ∑ᶠ v ∈ CoversAndRothBounds.aevalEqZero_3 E {w}, Real.log (v (algebraMap F E D)) =
      ∑ᶠ q ∈ p.primesOver (𝓞 E), h q := by
    refine finsum_mem_eq_of_bijOn (fun v : FinitePlace E => v.maximalIdeal.asIdeal) ⟨?_, ?_, ?_⟩ ?_
    · intro v hvImpl
      obtain ⟨w', hw', hvw⟩ := hvImpl
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact ⟨v.maximalIdeal.isPrime, ⟨hvw.symm⟩⟩
    · intro v₁ _ v₂ _ h12
      exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h12)
    · intro q hq
      obtain ⟨hqp, algebraMapInProof_162⟩ := hq
      have hNeInProof : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q
      refine ⟨FinitePlace.mk ⟨q, hqp, hNeInProof⟩, ?_, ?_⟩
      · refine ⟨w, rfl, ?_⟩
        rw [FinitePlace.maximalIdeal_mk]
        exact algebraMapInProof_162.over.symm
      · simp [FinitePlace.maximalIdeal_mk]
    · intro v hvImpl
      rw [algebraMapEqMaximalIdeal w v hvImpl D, Real.log_pow]
  rw [step1Impl, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [h, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  have := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  exact_mod_cast this

private lemma idealStrictBound_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem logLeMax_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (D : F) (hD : D ≠ 0)
    (h : w D < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w D) := by
  obtain ⟨k, hk⟩ := idealIdentity_40 w hD
  have hN := idealStrictBound_3 w
  rw [hk] at h ⊢
  have hk' : k < 0 := by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (one_le_zpow₀ hN.le hc))
  rw [Real.log_zpow]
  have hk1Impl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hl : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_pos hN
  nlinarith

theorem logBound_325 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (s t : F) (hs0 : s ≠ 0)
    (ht0Impl : t ≠ 0) (hs : w s < 1) (ht : w t < 1) :
    2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (s * t)) := by
  have h1 := logLeMax_2 w s hs0 hs
  have h2 := logLeMax_2 w t ht0Impl ht
  have hs' : w s ≠ 0 := (FinitePlace.pos_iff.mpr hs0).ne'
  have ht' : w t ≠ 0 := (FinitePlace.pos_iff.mpr ht0Impl).ne'
  rw [map_mul, Real.log_mul hs' ht']
  linarith

private lemma submoduleLeOne {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (k : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at this
  simpa using this

theorem logIdealLeFinrank {F : Type} [Field F] [NumberField F] (k : ℕ) (hk : 0 < k) :
    primeSum {w : FinitePlace F | w (k : F) ≠ 1} ≤ finrank ℚ F * Real.log k := by
  have hk0Impl : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (k : F)).Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) hk0Impl
  set T := hfin.toFinset
  have hmem : ∀ w, w ∈ T ↔ w (k : F) ≠ 1 := by
    intro w; simp [T, Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hST : {w : FinitePlace F | w (k : F) ≠ 1} = (T : Set (FinitePlace F)) := by
    ext w; simp [hmem]
  have hprodImpl : ∏ w ∈ T, w (k : F) = ((|Algebra.norm ℚ (k : F)|⁻¹ : ℚ) : ℝ) := by
    rw [← FinitePlace.prod_eq_inv_abs_norm hk0Impl]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro w hw; exact (hmem w).mpr hw
  have hnorm : Algebra.norm ℚ (k : F) = (k : ℚ) ^ finrank ℚ F := by
    rw [show (k : F) = algebraMap ℚ F k by simp, Algebra.norm_algebraMap]
  have differentiableOnEqExp : ∑ w ∈ T, Real.log (w (k : F)) = -(finrank ℚ F * Real.log k) := by
    rw [← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr hk0Impl).ne'), hprodImpl, hnorm]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
  unfold primeSum
  rw [hST, finsum_mem_coe_finset]
  have : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (k : F)) := by
    intro w hw
    refine logLeMax_2 w _ hk0Impl (lt_of_le_of_ne (submoduleLeOne w k) ?_)
    exact (hmem w).mp hw
  calc ∑ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ T, -Real.log (w (k : F)) := Finset.sum_le_sum this
    _ = finrank ℚ F * Real.log k := by rw [Finset.sum_neg_distrib, differentiableOnEqExp, neg_neg]

private lemma memSingletonIffFinitePlaceEq {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w₁})
    (h₂ : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w₂}) : w₁ = w₂ := by
  obtain ⟨a, ha, h1⟩ := h₁
  obtain ⟨b, hb, h2⟩ := h₂
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))

theorem sumEqFinitePlace {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (gIdentity_8 : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ v, f v = ∑ᶠ w : FinitePlace F, ∑ᶠ v ∈ CoversAndRothBounds.aevalEqZero_3 E {w}, f v := by
  classical
  have hex : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ CoversAndRothBounds.aevalEqZero_3 E {w} := by
    intro v
    have hvImpl : v ∈ CoversAndRothBounds.aevalEqZero_3 E (Set.univ : Set (FinitePlace F)) := by
      rw [(gIdentity_8.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := hvImpl
    exact ⟨w, w, rfl, hw⟩
  choose π hπ using hex
  have isAbovePlace_4 : ∀ w, CoversAndRothBounds.aevalEqZero_3 E {w} = {v | π v = w} := by
    intro w; ext v; constructor
    · intro hvImpl; exact memSingletonIffFinitePlaceEq (hπ v) hvImpl
    · intro hvImpl
      simp only [Set.mem_ofPred_eq] at hvImpl
      rw [← hvImpl]; exact hπ v
  set T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set (FinitePlace E)) := by
    intro v hvImpl; simpa [T] using hvImpl
  have hinner : ∀ w, ∑ᶠ v ∈ CoversAndRothBounds.aevalEqZero_3 E {w}, f v = ∑ v ∈ T with π v = w, f v := by
    intro w
    rw [isAbovePlace_4 w, finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T), Finset.sum_filter]
    · rfl
    · intro v hvImpl
      refine hsub fun h0 => hvImpl ?_
      simp [Set.indicator_apply, h0]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image π), finsum_eq_sum_of_support_subset f hsub]
  · convert (Finset.sum_fiberwise_of_maps_to (fun v hvImpl => Finset.mem_image_of_mem π hvImpl) (f := f)).symm
  · intro w hw
    by_contra hn
    apply hw
    refine Finset.sum_eq_zero fun v hvImpl => ?_
    rw [Finset.mem_filter] at hvImpl
    exact absurd (hvImpl.2 ▸ Finset.mem_image_of_mem π hvImpl.1) hn

end Arithmetic.MilnorWood.PlaneCurves.FinsumSetCoeEqFinsumMemOneLeZpowTheory
