module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Coeff
import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceBound
import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceLeSum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open NumberField Height Module MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {F : Type} [Field F] [NumberField F]

theorem logHeightBound_43 (z : Fin (r + 1) → F) (c : S → F) : logHeight z ≤ logHeight (isHomogeneousEqEval_2 z c) := by
  have h : z = isHomogeneousEqEval_2 z c ∘ fun l => oneLeValuation S r (l, none) := by
    funext l
    simp [isHomogeneousEqEval_2, inlIdentity]
  calc logHeight z = logHeight (isHomogeneousEqEval_2 z c ∘ fun l => oneLeValuation S r (l, none)) := congrArg _ h
    _ ≤ logHeight (isHomogeneousEqEval_2 z c) := logHeight_comp_le _ _

private theorem heightOneSpectrumLeLogHeight_2 (x : F) :
    ∑ᶠ w : FinitePlace F, (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hpos := Corollaries.GeneratedCotangent.EffectiveFormImpl.hCorollariesGeneratedCotangent.supportGtPosLog x
  have hfin : ∑ᶠ w : FinitePlace F,
      (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    refine finsum_le_finsum (hpos.subset fun w hw => ?_) hpos fun w => ?_
    · have h1 : 1 < w x := by
        by_contra h
        exact hw (if_neg h)
      exact ne_of_gt (lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _))
    · split_ifs with h
      · exact (Corollaries.GeneratedCotangent.EffectiveFormImpl.hCorollariesGeneratedCotangent.logBound_170 w h).trans (le_max_right _ _)
      · exact Real.posLog_nonneg
  linarith

private theorem oneLtSub_2 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : LogForms ρ) (ω' : LogForms ρ') (hΛ : ω'.Λ = dimInProof_10 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (w : FinitePlace F)
    (hY : ∀ o, ω'.Λ o = ∅ → ∃ j, w (isHomogeneousEqEval_2 z c o) < w (isHomogeneousEqEval_2 z c j))
    (hz : ¬ ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) :
    ∃ s, 1 < w (c s) ∨ 1 < w (c s)⁻¹ ∨ 1 < w (1 - c s)⁻¹ := by
  push_neg at hz
  obtain ⟨o, ho, hmax⟩ := hz
  have hValueNonneg_27 : ω'.Λ (oneLeValuation S r (o, none)) = ∅ := by
    rw [hΛ]
    ext j'
    simp [dimInProof_10, ho]
  obtain ⟨j, hj⟩ := hY _ hValueNonneg_27
  have submoduleZMod_125 : inlIdentity c (none : CorollariesLogCotangentCarrier S) = 1 := rfl
  simp only [isHomogeneousEqEval_2, Equiv.symm_apply_apply, submoduleZMod_125, mul_one, map_mul] at hj
  have hvImpl : 1 < w (inlIdentity c ((oneLeValuation S r).symm j).2) := by
    by_contra h
    push_neg at h
    have := mul_le_mul (hmax ((oneLeValuation S r).symm j).1) h (by positivity) (by positivity)
    linarith
  generalize ((oneLeValuation S r).symm j).2 = κ at hvImpl
  rcases κ with _ | ⟨s, t⟩
  · simp [inlIdentity] at hvImpl
  refine ⟨s, ?_⟩
  fin_cases t
  · simp [inlIdentity] at hvImpl
    exact Or.inl hvImpl
  · simp [inlIdentity] at hvImpl
    exact Or.inr (Or.inl (by simpa using hvImpl))
  · simp [inlIdentity] at hvImpl
    have hle := FinitePlace.add_le w 1 (-c s)
    rw [← sub_eq_add_neg, map_one, map_neg_eq_map] at hle
    rcases lt_max_iff.1 (lt_of_lt_of_le hvImpl hle) with h | h
    · exact absurd h (lt_irrefl 1)
    · exact Or.inl h
  · simp [inlIdentity] at hvImpl
    exact Or.inr (Or.inr (by simpa using hvImpl))

private theorem logBound_564 {ι : Type} [Fintype ι] (uLiftPlace MatrixRootCondition : FinitePlace F → Prop)
    {detLaw : DecidablePred uLiftPlace} {totalDegreeEqElim : DecidablePred MatrixRootCondition} (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hMap_293 : ∀ w, MatrixRootCondition w → uLiftPlace w) (hLtInProof_16 : ∀ w, uLiftPlace w → MatrixRootCondition w ∨ ∃ i, 1 < w (x i)) {B : ℝ}
    (hB : ∑ i, logHeight₁ (x i) ≤ B) :
    ∑ᶠ w, (if uLiftPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ᶠ w, (if MatrixRootCondition w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + B := by
  have hN : ∀ w : FinitePlace F, 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_pos <| by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have honeImpl : ∀ i, {w : FinitePlace F | 1 < w (x i)}.Finite := fun i =>
    (FinitePlace.hasFiniteMulSupport (hx i)).subset fun w hw => ne_of_gt hw
  have hH : 0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  by_cases hfin : {w | MatrixRootCondition w}.Finite
  swap
  · have hinf : (Function.support fun w : FinitePlace F =>
        if uLiftPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Infinite := fun h =>
      hfin (h.subset fun w hw => by
        simp only [Function.mem_support]
        rw [if_pos (hMap_293 w hw)]
        exact (hN w).ne')
    rw [finsum_of_infinite_support hinf]
    exact add_nonneg (finsum_nonneg fun w => ite_nonneg (hN w).le le_rfl) (hH.trans hB)
  have supportInProof_11 : ({w | MatrixRootCondition w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}).Finite :=
    hfin.union (Set.finite_iUnion honeImpl)
  have hsub : ∀ (Q : FinitePlace F → Prop) [DecidablePred Q],
      (∀ w, Q w → w ∈ {w | MatrixRootCondition w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}) →
      (Function.support fun w => if Q w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
        supportInProof_11.toFinset := by
    intro Q _ hQ w hw
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw (if_neg fun hq => h (hQ w hq))
  have logInProof_158 : ∀ w, uLiftPlace w → w ∈ {w | MatrixRootCondition w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)} := fun w hw =>
    (hLtInProof_16 w hw).elim Or.inl fun ⟨i, hi⟩ => Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hi : ∀ i, ∑ w ∈ supportInProof_11.toFinset,
      (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤ logHeight₁ (x i) := by
    intro i
    rw [← finsum_eq_sum_of_support_subset _ (hsub (fun w => 1 < w (x i)) fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))]
    exact heightOneSpectrumLeLogHeight_2 (x i)
  rw [finsum_eq_sum_of_support_subset _ (hsub uLiftPlace logInProof_158),
    finsum_eq_sum_of_support_subset _ (hsub MatrixRootCondition fun w hw => Or.inl hw)]
  calc ∑ w ∈ supportInProof_11.toFinset, (if uLiftPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ w ∈ supportInProof_11.toFinset, ((if MatrixRootCondition w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs : 0 ≤ ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
          Finset.sum_nonneg fun i _ => ite_nonneg (hN w).le le_rfl
        have hz0Impl : 0 ≤ if MatrixRootCondition w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 :=
          ite_nonneg (hN w).le le_rfl
        by_cases hY : uLiftPlace w
        · rw [if_pos hY]
          rcases hLtInProof_16 w hY with hz | ⟨i, hxi⟩
          · rw [if_pos hz]
            linarith
          · have h1 := Finset.single_le_sum
              (f := fun j => if 1 < w (x j) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
              (fun j _ => ite_nonneg (hN w).le le_rfl) (Finset.mem_univ i)
            simp only [if_pos hxi] at h1
            linarith
        · rw [if_neg hY]
          exact add_nonneg hz0Impl hs
    _ = ∑ w ∈ supportInProof_11.toFinset, (if MatrixRootCondition w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, ∑ w ∈ supportInProof_11.toFinset,
            (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hi i).trans hB)

theorem logHeightBound_48 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : LogForms ρ) (ω' : LogForms ρ') (hΛ : ω'.Λ = dimInProof_10 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) :
    ω'.heightOneSpectrumValuation_2 (isHomogeneousEqEval_2 z c) ≤
      ω.heightOneSpectrumValuation_2 z + ∑ s, (3 * logHeight₁ (c s) + finrank ℚ F * Real.log 2) := by
  have hc' : ∀ s, 1 - c s ≠ 0 := fun s h => hc1 s (sub_eq_zero.1 h).symm
  have hMap_293 : ∀ w : FinitePlace F, (∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) →
      ∀ o, ω'.Λ o = ∅ → ∃ j, w (isHomogeneousEqEval_2 z c o) < w (isHomogeneousEqEval_2 z c j) := by
    intro w hw o' ho'
    rw [hΛ] at ho'
    have h2 : ((oneLeValuation S r).symm o').2 = none := by
      by_contra h
      have hm : o' ∈ dimInProof_10 ω.Λ o' := by simp [dimInProof_10, h]
      rw [ho'] at hm
      simp at hm
    have h1 : ω.Λ ((oneLeValuation S r).symm o').1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' : oneLeValuation S r (m, none) ∈ dimInProof_10 ω.Λ o' := by simp [dimInProof_10, hm, h2]
      rw [ho'] at hm'
      simp at hm'
    obtain ⟨j, hj⟩ := hw _ h1
    refine ⟨oneLeValuation S r (j, none), ?_⟩
    simp only [isHomogeneousEqEval_2, Equiv.symm_apply_apply, h2]
    simpa [inlIdentity] using hj
  rw [AevalMvPowerSeriesTheory.logStrictBound_6 ω', AevalMvPowerSeriesTheory.logStrictBound_6 ω]
  refine logBound_564 (fun w => ∀ o, ω'.Λ o = ∅ → ∃ j, w (isHomogeneousEqEval_2 z c o) < w (isHomogeneousEqEval_2 z c j))
    (fun w => ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j))
    (fun p : S × Fin 3 => ![c p.1, (c p.1)⁻¹, (1 - c p.1)⁻¹] p.2) ?_ hMap_293 ?_ ?_
  · rintro ⟨s, i⟩
    fin_cases i <;> simp [hc0 s, hc' s]
  · intro w hw
    by_cases hz : ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)
    · exact Or.inl hz
    · obtain ⟨s, hs⟩ := oneLtSub_2 ω ω' hΛ z c w hw hz
      right
      rcases hs with h | h | h
      · exact ⟨(s, 0), by simpa using h⟩
      · exact ⟨(s, 1), by simpa using h⟩
      · exact ⟨(s, 2), by simpa using h⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := logHeight₁_sub_le (1 : F) (c s)
    rw [logHeight₁_one, NumberField.totalWeight_eq_finrank] at h1
    simp [Fin.sum_univ_three, logHeight₁_inv]
    linarith

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
