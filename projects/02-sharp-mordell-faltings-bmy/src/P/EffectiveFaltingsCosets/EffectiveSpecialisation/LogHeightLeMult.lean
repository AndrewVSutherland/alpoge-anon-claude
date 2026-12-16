module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Arithmetic.V

private theorem oneIdentity_56 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNeInProof
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNeInProof))

theorem logHeightLeMult {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (hjaImpl : ∀ v, j (a v) ≠ 0) (hjb : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (adjugateMatrix : InfinitePlace F → ℝ)
    (hOneLeAdjugateMatrix : ∀ v, 1 ≤ adjugateMatrix v) (infinitePlaceInProof_44 : ∀ (v : InfinitePlace F) i, v (y i) ≤ adjugateMatrix v * v (j (a v)))
    (subfieldInProof : FinitePlace F → ℝ) (hOneLeSubfield : ∀ w, 1 ≤ subfieldInProof w) (mulSupportSubfield : (Function.mulSupport subfieldInProof).Finite)
    (aevalPderiv_5 : ∀ (w : FinitePlace F) i, w (y i) ≤ subfieldInProof w * w (j (b w))) :
    logHeight y ≤
      infinitePlaceMult j u a b + ∑ v, (v.mult : ℝ) * Real.log (adjugateMatrix v) + ∑ᶠ w, Real.log (subfieldInProof w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, coefficientNormInProof⟩ := oneIdentity_56 y
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_56 j
  set T := T1 ∪ T2Impl ∪ mulSupportSubfield.toFinset with hT
  have hMulBound_26 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have hEquivIdentity_4 : ∀ w ∉ T, w ∉ T2Impl := fun w hw h => hw (by simp [hT, h])
  have hEquivIdentity_5 : ∀ w ∉ T, subfieldInProof w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have hInfinitePlace_14 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have hFinitePlace_12 : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (adjugateMatrix v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (hjaImpl v)
    have hK : 0 < adjugateMatrix v := lt_of_lt_of_le zero_lt_one (hOneLeAdjugateMatrix v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (hInfinitePlace_14 v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (infinitePlaceInProof_44 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (subfieldInProof w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (hjb w)
    have hK : 0 < subfieldInProof w := lt_of_lt_of_le zero_lt_one (hOneLeSubfield w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (hFinitePlace_12 w) ?_
    rw [mul_comm]
    exact ciSup_le (aevalPderiv_5 w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [coefficientNormInProof w (hMulBound_26 w hw) i hi]
    · rw [← coefficientNormInProof w (hMulBound_26 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have hFinitePlace_13 : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => hT2Impl w (hEquivIdentity_4 w hw) _ (hjb w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra hwTImpl
        exact hw (hout w hwTImpl))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (hInfinitePlace_14 v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => hFinitePlace_12 w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (hInfinitePlace_14 v) _).ne'),
      Real.log_prod (fun w _ => (hFinitePlace_12 w).ne')]
    simp only [Real.log_pow]
  have hS : infinitePlaceMult j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [infinitePlaceMult, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      exact hw (by simp only [hFinitePlace_13 w hwTImpl, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (subfieldInProof w) = ∑ w ∈ T, Real.log (subfieldInProof w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      exact hw (by simp only [hEquivIdentity_5 w hwTImpl, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
