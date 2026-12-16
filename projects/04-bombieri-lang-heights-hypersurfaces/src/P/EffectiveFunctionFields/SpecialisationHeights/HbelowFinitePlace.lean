import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open NumberField Module Real CoversAndRothBounds

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma wIdentity_27 {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ aevalEqZero_3 E {w})
    (h' : v ∈ aevalEqZero_3 E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma iffArithmeticCone {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ aevalEqZero_3 E X ↔ ∃ w ∈ X, v ∈ aevalEqZero_3 E {w} := by
  simp [aevalEqZero_3]

private lemma unionIdentity_21 (X Y : Set (FinitePlace F)) : aevalEqZero_3 E (X ∪ Y) = aevalEqZero_3 E X ∪ aevalEqZero_3 E Y := by
  ext v
  simp only [aevalEqZero_3, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma hermiteCondition {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : aevalEqZero_3 E X ⊆ aevalEqZero_3 E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma algebraMapBound_27 (hR : SubringMatrixCondition_2) {v : FinitePlace E} {w : FinitePlace F}
    (hvImpl : v ∈ aevalEqZero_3 E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', hpowImpl⟩ := (hR E v).2 F
  obtain rfl := wIdentity_27 hv' hvImpl
  rw [hpowImpl, hpowImpl]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma finitePlaceIsUnramifiedIn [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, hElimMembership, hb0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with htdef
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← htdef, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hb0Impl)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, hIsLocalRingEqBy, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have hBNotMemRoots : b ∈ P := Ideal.le_of_dvd hdvd hElimMembership
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) hBNotMemRoots
  have htwImpl : t ∈ w.maximalIdeal.asIdeal := by
    rw [hIsLocalRingEqBy.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 htwImpl).ne

private lemma finrankBound_96 (hA : CurvesImpl.NumberFieldFinitePlaceCondition_19) {N : ℕ} (hN : 0 < N) :
    finrank F E * primeSum {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have intermediateFieldInProof_132 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 intermediateFieldInProof_132),
      FinitePlace.prod_eq_inv_abs_norm intermediateFieldInProof_132, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport intermediateFieldInProof_132).subset fun v hvImpl => ?_
    intro h1
    apply hvImpl
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem hbelowFinitePlace : CurvesLiftCondition := by
  intro hP numInProof_5 hA hR F E _ _ _ _ _ _ S N hS hN
  have hupImpl := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ aevalEqZero_3 E {w} := by
    intro v
    have hvImpl : v ∈ aevalEqZero_3 E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := iffArithmeticCone.1 hvImpl
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose valuationIdentity_2 hValuationIdentityEqInr hValuationIdentityEqInr_2 valuationIdentityFinitePlace valuationIdentityFinitePlace_2 using fun w : FinitePlace F => (hR F w).1
  set GaussianRealDistCondition : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with finitePlace_32
  set powerSeries : Set (FinitePlace F) := S ∪ GaussianRealDistCondition with powerSeriesFinitePlace
  set SubalgebraInsertCondition_2 : Set (FinitePlace F) :=
    {w | w ∉ powerSeries ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with powerSeriesIsUnramifiedIn
  have inlInr : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hFinitePlaceIdentity_18 : GaussianRealDistCondition.Finite := FinitePlace.hasFiniteMulSupport inlInr
  have hPowerSeriesEqUnion : powerSeries.Finite := hS.union hFinitePlaceIdentity_18
  have hSubsetIdentity_4 : SubalgebraInsertCondition_2.Finite := (finitePlaceIsUnramifiedIn (F := F) (E := E)).subset fun w hw => hw.2
  have hDisjointEqDisjointLeft_4 : Disjoint powerSeries SubalgebraInsertCondition_2 := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => Place.normFinrank (.inr v) with contDiffAtInProof_19
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := aevalEqZero_3 E powerSeries with hAEqAdd
  set B := aevalEqZero_3 E SubalgebraInsertCondition_2 with hBdefImpl
  have hFinrankIdentity_6 : A.Finite := (hP.2.2.1 F E).2.1 powerSeries hPowerSeriesEqUnion
  have hCardinalIdentity : B.Finite := (hP.2.2.1 F E).2.1 SubalgebraInsertCondition_2 hSubsetIdentity_4
  have hBelowEqBy_2 : ∀ v ∈ B, below v ∈ SubalgebraInsertCondition_2 := by
    intro v hvImpl
    obtain ⟨w, hw, hvw⟩ := iffArithmeticCone.1 hvImpl
    rwa [wIdentity_27 (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v algebraMapInProof_153 integralClosureAdjoin => ?_
    obtain ⟨w, hw, hvw⟩ := iffArithmeticCone.1 algebraMapInProof_153
    have := hBelowEqBy_2 v integralClosureAdjoin
    rw [wIdentity_27 (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (valuationIdentity_2 (below v))) := by
    intro v a ha
    have h := hupImpl (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact algebraMapBound_27 hR (hbelow v) (valuationIdentityFinitePlace_2 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, hRestriction_5, hHbelow⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (hHbelow x hvx)
    simp only [contDiffAtInProof_19]
    linarith
  have hAlgebraMapIdentity_198 : ∀ v : FinitePlace E, 0 < v (algebraMap F E (valuationIdentity_2 (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (hValuationIdentityEqInr _))
  have hAlgebraMapIdentity_194 : ∀ v : FinitePlace E, v (algebraMap F E (valuationIdentity_2 (below v))) ≤ 1 :=
    fun v => (hupImpl (below v) v (hbelow v) _).1.2 (hValuationIdentityEqInr_2 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (valuationIdentity_2 (below v)))) with hudef
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [hudef]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hAlgebraMapIdentity_194 v))
  have hSupportEqSubset_3 : (Function.support u).Finite := hCardinalIdentity.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with hCEqAdd
  have hCNotMemAdjoin : ∀ v ∈ A, c v = ℓ v := by
    intro v hvImpl
    have integralClosureAdjoin : v ∉ B := Set.disjoint_left.1 hdisj hvImpl
    simp [hCEqAdd, hudef, hvImpl, integralClosureAdjoin]
  have hCBound_2 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (valuationIdentity_2 (below v)))) := by
    intro v hvImpl
    have algebraMapInProof_153 : v ∉ A := Set.disjoint_right.1 hdisj hvImpl
    simp [hCEqAdd, hudef, hvImpl, algebraMapInProof_153]
  have hOneBound_27 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v algebraMapInProof_153 integralClosureAdjoin
    simp [hCEqAdd, hudef, algebraMapInProof_153, integralClosureAdjoin]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (hFinrankIdentity_6.union hCardinalIdentity).subset fun v hvImpl => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hvImpl (hOneBound_27 v h.1 h.2)
  · intro h
    refine hCNotMemAdjoin v ?_
    rcases h with h | h
    · exact hermiteCondition Set.subset_union_left h
    · refine iffArithmeticCone.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (hupImpl (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro hValuationIff
    by_cases algebraMapInProof_153 : v ∈ A
    · rw [hCNotMemAdjoin v algebraMapInProof_153]; exact hℓ v
    by_cases integralClosureAdjoin : v ∈ B
    · rw [hCBound_2 v integralClosureAdjoin]
      obtain ⟨ϖ, hValueNeZero_16, hOneStrictBound_5, hRestriction_5, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := hValuationIff ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact hOneStrictBound_5)
      have := Real.log_le_log (FinitePlace.pos_iff.2 hValueNeZero_16) (hb.le.trans hbu)
      simp only [contDiffAtInProof_19]
      linarith
    · rw [hOneBound_27 v algebraMapInProof_153 integralClosureAdjoin]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have hAlgebraMapEqFinitePlace : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases algebraMapInProof_153 : v ∈ A
    · rw [hCNotMemAdjoin v algebraMapInProof_153]
      have := Real.log_nonpos hAlgebraMapEqFinitePlace.le hva.le
      simp only [contDiffAtInProof_19]
      linarith
    by_cases integralClosureAdjoin : v ∈ B
    · rw [hCBound_2 v integralClosureAdjoin]
      have := Real.log_le_log hAlgebraMapEqFinitePlace (hK1 v a hva)
      simp only [contDiffAtInProof_19]
      linarith
    · rw [hOneBound_27 v algebraMapInProof_153 integralClosureAdjoin]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [contDiffAtInProof_19] at this
      linarith
  · have hPowerSeriesIdentity_17 := numInProof_5 F E (powerSeries ∪ SubalgebraInsertCondition_2) (hPowerSeriesEqUnion.union hSubsetIdentity_4) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [unionIdentity_21] at hPowerSeriesIdentity_17
    have hUnionEqFinsumMemUnion : primeSum (A ∪ B) = primeSum A + primeSum B := finsum_mem_union hdisj hFinrankIdentity_6 hCardinalIdentity
    have hpT : primeSum (powerSeries ∪ SubalgebraInsertCondition_2) = primeSum powerSeries + primeSum SubalgebraInsertCondition_2 :=
      finsum_mem_union hDisjointEqDisjointLeft_4 hPowerSeriesEqUnion hSubsetIdentity_4
    have hPowerSeriesEqBy_5 : primeSum powerSeries ≤ primeSum S + primeSum GaussianRealDistCondition := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS hFinitePlaceIdentity_18
      have h0 := (hP.1 F (S ∩ GaussianRealDistCondition) (S ∩ GaussianRealDistCondition)).1
      simp only [primeSum] at h0 ⊢
      linarith
    have hAb := hA F E SubalgebraInsertCondition_2 u hSubsetIdentity_4 hu0 hSupportEqSubset_3 fun w hw => ⟨valuationIdentity_2 w, hValuationIdentityEqInr w, hValuationIdentityEqInr_2 w, fun v hvImpl => by
      have integralClosureAdjoin : v ∈ B := iffArithmeticCone.2 ⟨w, hw, hvImpl⟩
      rw [wIdentity_27 hvImpl (hbelow v)]
      simp [hudef, integralClosureAdjoin]⟩
    have hN' := finrankBound_96 (F := F) (E := E) hA hN
    have hCoeffMemComap : ∑ᶠ v, A.indicator ℓ v = primeSum A := (finsum_mem_def _ _).symm
    have hpB : ∑ᶠ v, B.indicator ℓ v = primeSum B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = primeSum A + primeSum B - ∑ᶠ v, u v := by
      simp only [hCEqAdd, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, hCoeffMemComap, hpB]
      · exact hFinrankIdentity_6.subset (Set.support_indicator_subset)
      · exact hCardinalIdentity.subset (Set.support_indicator_subset)
      · exact (hFinrankIdentity_6.union hCardinalIdentity).subset fun v hvImpl => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at hvImpl
      · exact hSupportEqSubset_3
    have hmul : (finrank F E : ℝ) * primeSum powerSeries ≤ finrank F E * (primeSum S + primeSum GaussianRealDistCondition) :=
      mul_le_mul_of_nonneg_left hPowerSeriesEqBy_5 (Nat.cast_nonneg _)
    rw [hc]
    rw [hUnionEqFinsumMemUnion, hpT] at hPowerSeriesIdentity_17
    nlinarith

end Arithmetic.MilnorWood.Cone
