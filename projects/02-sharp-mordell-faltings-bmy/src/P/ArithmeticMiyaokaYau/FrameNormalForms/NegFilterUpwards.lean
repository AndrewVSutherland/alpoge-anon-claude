import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter

namespace ExistsMinBddBelowTheory

variable {K : Type} [Field K] {A : Subfield K}

theorem filterUpwardsInProof {f g : IsCompactContDiffCondition K → ℝ} (hf : EvenEvenData A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : EvenEvenData A g := by
  obtain ⟨S, T, hSA, sumCondition_5, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, sumCondition_5, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem zeroGt_6 : EvenEvenData A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem logGt_7 (hS : MaxGenCondition) {f : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) : EvenEvenData A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, sumCondition_5, ⟨t, ht, ht0Impl⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, sumCondition_5, hs, ⟨t, ht, ht0Impl⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, ht0Impl⟩).ne']
  · refine filterUpwardsInProof zeroGt_6 ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.submoduleEqTop S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem genEqLog (hS : MaxGenCondition) {f : IsCompactContDiffCondition K → ℝ} (hf : EvenEvenData A f) :
    ∃ g, ProjectiveVarietiesCondition A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, sumCondition_5, ⟨s, hs, hs0⟩, ⟨t, ht, ht0Impl⟩, hf⟩ := hf
  refine ⟨fun τ => τ.submoduleEqTop S / τ.submoduleEqTop T, ⟨S, T, hSA, sumCondition_5, ⟨t, ht, ht0Impl⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.submoduleEqTop S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.submoduleEqTop T := h2.2.mpr ⟨t, ht, ht0Impl⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem filterUpwardsLogGt (hS : MaxGenCondition) {f g : IsCompactContDiffCondition K → ℝ} (hg : ProjectiveVarietiesCondition A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : EvenEvenData A f :=
  filterUpwardsInProof (logGt_7 hS hg) (h.mono fun _ h => h.symm)

theorem logEqMax_2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem logEqMin_2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem logIdentity_181 {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem mulGt_101 (hS : MaxGenCondition) (hM : GenAtomAlgSpanData A) {f : IsCompactContDiffCondition K → ℝ} (hf : EvenEvenData A f) (n : ℕ) :
    EvenEvenData A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := genEqLog hS hf
  refine filterUpwardsLogGt hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end ExistsMinBddBelowTheory

open ExistsMinBddBelowTheory in
theorem negFilterUpwards : ArithmeticEffectiveFormCondition_7 := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, EvenEvenData A f → EvenEvenData A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := genEqLog hS hf
    refine filterUpwardsLogGt hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => filterUpwardsInProof hf hfg, fun f hf => logGt_7 hS hf, zeroGt_6, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := genEqLog hS hf
    obtain ⟨g', hg', hSumIdentity_20⟩ := genEqLog hS hf'
    refine filterUpwardsLogGt hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, hSumIdentity_20] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact filterUpwardsInProof (mulGt_101 hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact filterUpwardsInProof (neg _ (mulGt_101 hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := genEqLog hS hf
    obtain ⟨g', hg', hSumIdentity_20⟩ := genEqLog hS hf'
    refine filterUpwardsLogGt hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, hSumIdentity_20] with τ h h'
    rw [h.2, h'.2, logEqMax_2 h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := genEqLog hS hf
    obtain ⟨g', hg', hSumIdentity_20⟩ := genEqLog hS hf'
    refine filterUpwardsLogGt hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, hSumIdentity_20] with τ h h'
    rw [h.2, h'.2, logEqMin_2 h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => genEqLog hS (hf i)
    refine filterUpwardsLogGt hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [logIdentity_181 fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end Arithmetic.Parshin.SpecialisationHeights
