import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open NumberField Module IsDedekindDomain

variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

variable (E) in
private def finitePlace_3 (w : FinitePlace E₁) : FinitePlace E :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 E))

variable (E) in
private def maximalIdealAsIdeal (w : FinitePlace E₁) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 E) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 E)

private theorem algebraMapEqFinitePlace_3 (w : FinitePlace E₁) (x : E) :
    w (algebraMap E E₁ x) = finitePlace_3 E w x ^ maximalIdealAsIdeal E w := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.maximalIdeal.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (K := E) (L := E₁)
    (w.maximalIdeal.under (𝓞 E)) w.maximalIdeal x
  have h1 : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w := FinitePlace.mk_maximalIdeal w
  rw [h1] at h
  exact h

private theorem maximalIdealAsIdeal_4 {w : FinitePlace E₁} {v : FinitePlace E} (h : finitePlace_3 E w = v) :
    w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
  subst h
  exact ⟨by simp [finitePlace_3, FinitePlace.maximalIdeal_mk]⟩

private theorem finitePlaceIdentity_18 (v : FinitePlace E) : {w : FinitePlace E₁ | finitePlace_3 E w = v}.Finite := by
  refine Set.Finite.of_finite_image (f := fun w : FinitePlace E₁ => w.maximalIdeal.asIdeal) ?_ ?_
  · refine (IsDedekindDomain.primesOver_finite v.maximalIdeal.asIdeal (𝓞 E₁)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.maximalIdeal.isPrime, maximalIdealAsIdeal_4 hw⟩
  · intro w₁ _ w₂ _ h
    exact (FinitePlace.maximalIdeal_inj w₁ w₂).1 (HeightOneSpectrum.ext h)

private theorem sumMembership_95 (v : FinitePlace E) :
    ∑ w ∈ (finitePlaceIdentity_18 (E₁ := E₁) v).toFinset, maximalIdealAsIdeal E w = finrank E E₁ := by
  rw [IsFractionRing.finrank_eq (𝓞 E) E (𝓞 E₁) E₁, ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal]
  refine Finset.sum_bij' (fun w hw => ⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, maximalIdealAsIdeal_4
      ((finitePlaceIdentity_18 v).mem_toFinset.1 hw)⟩)
    (fun q _ => FinitePlace.mk ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_univ _
  · intro q _
    rw [Set.Finite.mem_toFinset]
    show FinitePlace.mk ((FinitePlace.mk _).maximalIdeal.under (𝓞 E)) = v
    rw [FinitePlace.maximalIdeal_mk]
    conv_rhs => rw [← FinitePlace.mk_maximalIdeal v]
    congr 1
    ext1
    exact (q.2.2.over).symm
  · intro w _
    exact FinitePlace.mk_maximalIdeal w
  · intro q _
    ext1
    simp [FinitePlace.maximalIdeal_mk]
  · intro w _
    rfl

private theorem finitePlaceEqFinrank_7 (f : FinitePlace E → ℝ) (hf : f.support.Finite) :
    (fun w : FinitePlace E₁ => (maximalIdealAsIdeal E w : ℝ) * f (finitePlace_3 E w)).support.Finite ∧
      ∑ᶠ w : FinitePlace E₁, (maximalIdealAsIdeal E w : ℝ) * f (finitePlace_3 E w) = finrank E E₁ * ∑ᶠ v, f v := by
  classical
  have hU : (finitePlace_3 E ⁻¹' f.support : Set (FinitePlace E₁)).Finite :=
    hf.preimage' fun v _ => finitePlaceIdentity_18 v
  have hsub : (fun w : FinitePlace E₁ => (maximalIdealAsIdeal E w : ℝ) * f (finitePlace_3 E w)).support ⊆ hU.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    exact right_ne_zero_of_mul hw
  refine ⟨hU.subset (by simpa using hsub), ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp),
    ← Finset.sum_fiberwise_of_maps_to (g := finitePlace_3 E) (t := hf.toFinset) (fun w hw => by simpa using hw),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hvImpl => ?_
  have hfil : hU.toFinset.filter (fun w => finitePlace_3 E w = v) = (finitePlaceIdentity_18 (E₁ := E₁) v).toFinset := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      simpa using hvImpl
  rw [hfil, ← sumMembership_95 (E₁ := E₁) v, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(finitePlaceIdentity_18 v).mem_toFinset.1 hw]

open Classical in
private theorem univEqFinrank_4 (v : InfinitePlace E) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v), (w.mult : ℝ) =
      finrank E E₁ * v.mult := by
  have hsetImpl : ∀ w : InfinitePlace E₁, w.comap (algebraMap E E₁) = v ↔ w.LiesOver v := by
    intro w
    constructor
    · rintro rfl
      exact ⟨rfl⟩
    · intro h
      exact InfinitePlace.LiesOver.comap_eq w v
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank (L := E₁) v
  set s := Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v)
  have hu : (InfinitePlace.unramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.unramifiedPlacesOver, hsetImpl]
  have hr : (InfinitePlace.ramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => ¬ w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.ramifiedPlacesOver, hsetImpl]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun w => w.IsUnramified E)]
  have h1 : ∀ w ∈ s.filter (fun w => w.IsUnramified E), (w.mult : ℝ) = v.mult := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← hw.1, hw.2.eq]
  have h2 : ∀ w ∈ s.filter (fun w => ¬ w.IsUnramified E), (w.mult : ℝ) = 2 ∧ v.IsReal := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨?_, hw.1 ▸ (InfinitePlace.isRamified_iff.1 hw.2).2⟩
    have hc := InfinitePlace.not_isReal_iff_isComplex.2 (InfinitePlace.isRamified_iff.1 hw.2).1
    simp [InfinitePlace.mult, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun w hw => (h2 w hw).1), Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← key, hu, hr]
  by_cases hvImpl : v.IsReal
  · simp only [InfinitePlace.mult, hvImpl, ↓reduceIte]
    push_cast
    ring
  · have : s.filter (fun w => ¬ w.IsUnramified E) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun w hw => hvImpl (h2 w hw).2
    rw [this]
    simp

private theorem infinitePlaceEqFinrank_12 (f : InfinitePlace E → ℝ) :
    ∑ w : InfinitePlace E₁, (w.mult : ℝ) * f (w.comap (algebraMap E E₁)) = finrank E E₁ * ∑ v, (v.mult : ℝ) * f v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← univEqFinrank_4 v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2]

private lemma sumEqInfinitePlace_4 {F : Type} [Field F] [NumberField F] (g : Place F → ℝ) (hg : g.support.Finite) :
    ∑ᶠ w, g w = ∑ v : InfinitePlace F, g (.inl v) + ∑ᶠ v : FinitePlace F, g (.inr v) := by
  classical
  have ht : (fun v : FinitePlace F => g (.inr v)).support.Finite :=
    hg.preimage Sum.inr_injective.injOn
  have hs : g.support ⊆ (Finset.univ.disjSum ht.toFinset : Finset (Place F)) := by
    rintro (v | v) hvImpl
    · simp
    · simpa using hvImpl
  rw [finsum_eq_sum_of_support_subset g hs, Finset.sum_disjSum,
    finsum_eq_sum_of_support_subset _ (s := ht.toFinset) (by simp)]

private lemma evalIff_70 (Q : System) {E E₁ : Type} [Field E] [Field E₁] (ρ : E →+* E₁) (x' : Fin Q.N → E)
    {ν : E₁} (hν : ν ≠ 0)
    (idealSpan_48 : Q.formsImpl (Q.evalIff ν (ρ ∘ x')) = (fun z => (z.1, Q.evalIff ν (ρ ∘ z.2))) '' Q.formsImpl x')
    (v : AbsoluteValue E ℝ) (w : AbsoluteValue E₁ ℝ) (hmono : ∀ y y', v y ≤ v y' → w (ρ y) ≤ w (ρ y')) {c : E}
    (h : Q.HermiteCondition x' v c) : Q.HermiteCondition (Q.evalIff ν (ρ ∘ x')) w (ν * ρ c) := by
  obtain ⟨hc, z, hz, hle⟩ := h
  refine ⟨mul_ne_zero hν ((map_ne_zero ρ).2 hc), (z.1, Q.evalIff ν (ρ ∘ z.2)), idealSpan_48 ▸ ⟨z, hz, rfl⟩, fun p hp => ?_⟩
  simp only [System.evalIff, Function.comp_apply]
  rw [map_mul, map_zpow₀, mul_zpow, map_mul, map_zpow₀ w ν, ← map_zpow₀ ρ]
  exact mul_le_mul_of_nonneg_left (hmono _ _ (hle p hp)) (zpow_nonneg (apply_nonneg w ν) _)

theorem algebraMapInProof_59 : ValuationConditionJumpCondition_6 := by
  intro hPL _ hSLImpl _ Q F E _ _ _ _ _ x x' h hQ hM hS
  obtain ⟨hptImpl, splitsMinpoly, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨a, b, ha, hb, hbf, hsum⟩ := hS
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, ?_⟩
  have idealSpan_48 := ((hSLImpl Q E E₁ (algebraMap E E₁) x' ν hQ hptImpl hν).2.2 splitsMinpoly).2.1
  rw [hx]
  have hWiEqLeFloor : ∀ w : FinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have hMapNeZeroDistinct_2 : ∀ w : InfinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have hprodImpl := ((hPL E₁).2.2.1 ν hν)
  have hSupportEqBy_4 : {w : FinitePlace E₁ | w ν ≠ 1}.Finite :=
    hprodImpl.1.preimage (f := Sum.inr) Sum.inr_injective.injOn
  have hFinitePlaceIdentity_7 : (fun v : FinitePlace E => Real.log (v (b v))).support.Finite :=
    hbf.subset fun v hvImpl h1 => hvImpl (by simp [h1])
  obtain ⟨hfsImpl, hSupportIdentity⟩ := finitePlaceEqFinrank_7 (E₁ := E₁) _ hFinitePlaceIdentity_7
  refine ⟨fun w => ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))),
    fun w => ν * algebraMap E E₁ (b (finitePlace_3 E w)), fun w => ?_, fun w => ?_, ?_, ?_⟩
  · refine evalIff_70 Q _ x' hν idealSpan_48 _ _ (fun y y' hy => ?_) (ha _)
    show w (algebraMap E E₁ y) ≤ w (algebraMap E E₁ y')
    rwa [← InfinitePlace.comap_apply, ← InfinitePlace.comap_apply]
  · refine evalIff_70 Q _ x' hν idealSpan_48 _ _ (fun y y' hy => ?_) (hb _)
    show w _ ≤ w _
    rw [algebraMapEqFinitePlace_3, algebraMapEqFinitePlace_3]
    exact pow_le_pow_left₀ (apply_nonneg _ _) hy _
  · refine (hSupportEqBy_4.union (hbf.preimage' fun v _ => finitePlaceIdentity_18 v)).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    apply hw
    show w (ν * algebraMap E E₁ (b (finitePlace_3 E w))) = 1
    rw [map_mul, algebraMapEqFinitePlace_3, hc.1, hc.2, one_pow, one_mul]
  · have hinf : ∑ w : InfinitePlace E₁,
        (w.mult : ℝ) * Real.log (w (ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))))) =
        ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
          finrank E E₁ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (a v)) := by
      rw [← infinitePlaceEqFinrank_12 (fun v => Real.log (v (a v))), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, Real.log_mul (hMapNeZeroDistinct_2 w) ((map_ne_zero w).2 ((map_ne_zero _).2 (ha _).1)), mul_add,
        InfinitePlace.comap_apply]
    have hFinitePlaceIdentity_10 : (fun w : FinitePlace E₁ => Real.log (w ν)).support.Finite :=
      hSupportEqBy_4.subset fun w hw h1 => hw (by simp [h1])
    have hfin : ∑ᶠ w : FinitePlace E₁, Real.log (w (ν * algebraMap E E₁ (b (finitePlace_3 E w)))) =
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) +
          ∑ᶠ w : FinitePlace E₁, (maximalIdealAsIdeal E w : ℝ) * Real.log (finitePlace_3 E w (b (finitePlace_3 E w))) := by
      rw [← finsum_add_distrib hFinitePlaceIdentity_10 hfsImpl]
      refine finsum_congr fun w => ?_
      rw [map_mul, algebraMapEqFinitePlace_3,
        Real.log_mul (hWiEqLeFloor w) (pow_ne_zero _ ((map_ne_zero _).2 (hb _).1)), Real.log_pow]
    have hzeroImpl : ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) = 0 := by
      rw [← hprodImpl.2, sumEqInfinitePlace_4 _ (hprodImpl.1.subset fun w hw h1 => hw (by simp [h1]))]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      show _ = Real.log (w ν ^ w.mult)
      rw [Real.log_pow]
    rw [hinf, hfin, hSupportIdentity, ← Module.finrank_mul_finrank F E E₁]
    have hle := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) (finrank E E₁))
    push_cast
    linarith

end Arithmetic.MilnorWood.Cone
