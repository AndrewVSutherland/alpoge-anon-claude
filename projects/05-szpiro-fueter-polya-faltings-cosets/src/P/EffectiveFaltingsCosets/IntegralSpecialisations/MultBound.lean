module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UnivConditionCondition
open NumberField Arithmetic.V

private theorem oneIdentity_56 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNeInProof
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNeInProof))

open Classical in
private theorem supportGtLog_18 {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_56 j
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := oneIdentity_56 fun p : B × κ => u p.1 p.2
  refine (T2Impl ∪ SpanBoundArithmeticActionCondition).finite_toSet.subset fun w hw => ?_
  by_contra hwTImpl
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hwTImpl
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => coefficientNormMvPolynomial w hwTImpl.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [hT2Impl w hwTImpl.1 _ hj, Real.log_one]

open Classical in
theorem multBound_2 {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (adjugateMatrix : InfinitePlace F → ℝ) (subfieldInProof : FinitePlace F → ℝ) (aevalPderiv_5 : (Function.support subfieldInProof).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ adjugateMatrix v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      subfieldInProof w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    infinitePlaceMult j u a b ≤ infinitePlaceMult j' u' a' b' + ∑ v, (v.mult : ℝ) * adjugateMatrix v + ∑ᶠ w, subfieldInProof w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := supportGtLog_18 j u b hu
  have hg := supportGtLog_18 j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have hGenusEqG : (Function.support fun w : FinitePlace F => subfieldInProof w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (aevalPderiv_5.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((hGenusEqG.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib hGenusEqG hPs, finsum_add_distrib aevalPderiv_5 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * adjugateMatrix v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold infinitePlaceMult
  linarith

end Corollaries.LogCotangent.UnivConditionCondition
