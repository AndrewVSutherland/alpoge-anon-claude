module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveForm
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point
import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceLeSum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AevalMvPowerSeriesTheory
open NumberField Height Arithmetic.V IsDedekindDomain

private theorem oneIdentity_56 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNeInProof
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNeInProof))

open Classical in
theorem logHeightNeLog {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (hjaImpl : ∀ v, j (a v) ≠ 0)
    (hjb : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (adjugateMatrix : InfinitePlace F → ℝ) (hOneLeAdjugateMatrix : ∀ v, 1 ≤ adjugateMatrix v)
    (infinitePlaceInProof_44 : ∀ (v : InfinitePlace F) i, v (y i) ≤ adjugateMatrix v * v (j (a v)))
    (subfieldInProof : FinitePlace F → ℝ) (hOneLeSubfield : ∀ w, 1 ≤ subfieldInProof w) (mulSupportSubfield : (Function.mulSupport subfieldInProof).Finite)
    (aevalPderiv_5 : ∀ (w : FinitePlace F) i, w (y i) ≤ subfieldInProof w * w (j (b w))) :
    logHeight y ≤
      infinitePlaceMult j u a b + ∑ v, (v.mult : ℝ) * Real.log (adjugateMatrix v) + ∑ᶠ w, Real.log (subfieldInProof w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, coefficientNormInProof⟩ := oneIdentity_56 y
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_56 j
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := oneIdentity_56 fun p : B × κ => u p.1 p.2
  set T := T1 ∪ T2Impl ∪ SpanBoundArithmeticActionCondition ∪ mulSupportSubfield.toFinset with hT
  have hMulBound_26 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have hEquivIdentity_4 : ∀ w ∉ T, w ∉ T2Impl := fun w hw h => hw (by simp [hT, h])
  have hEquivIdentity_5 : ∀ w ∉ T, w ∉ SpanBoundArithmeticActionCondition := fun w hw h => hw (by simp [hT, h])
  have hPowEqOneLtPow : ∀ w ∉ T, subfieldInProof w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have hSpanIdentity_8 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => coefficientNormMvPolynomial w (hEquivIdentity_5 w hw) (b w, t) (hu0 w t)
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
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (subfieldInProof w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (hjb w)
    have hK : 0 < subfieldInProof w := lt_of_lt_of_le zero_lt_one (hOneLeSubfield w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (subfieldInProof w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (hFinitePlace_12 w) ?_
      rw [mul_comm]
      exact ciSup_le (aevalPderiv_5 w)
    linarith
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold infinitePlaceMult
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      refine hw ?_
      have := hSpanIdentity_8 w hwTImpl
      simp only [hc] at this
      simp only [hFinitePlace_13 w hwTImpl, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (subfieldInProof w) = ∑ w ∈ T, Real.log (subfieldInProof w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      exact hw (by simp only [hPowEqOneLtPow w hwTImpl, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      exact hw (hSpanIdentity_8 w hwTImpl))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem finitePlaceIffValuation_2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem logStrictBound_6 (ω : LogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.heightOneSpectrumValuation_2 z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold LogForms.heightOneSpectrumValuation_2
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← finitePlaceIffValuation_2, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem finitePlaceBound (ω : LogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.heightOneSpectrumValuation_2 z := by
  have hLogBound_38 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hbig : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [hzo, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hFinitePlaceEqBy_3 : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have hSupportGt_5 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hFinitePlaceEqBy_3.subset fun w hw => hbig (by
      by_contra h
      exact hw (if_neg h))
  have hSupportGt_3 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hFinitePlaceEqBy_3.subset fun w hw => hbig (by
      by_contra h
      refine hw (if_neg fun hMvPolynomialEqZero_2 => h (hP w hMvPolynomialEqZero_2)))
  rw [logStrictBound_6]
  refine finsum_le_finsum hSupportGt_3 hSupportGt_5 fun w => ?_
  by_cases hMvPolynomialEqZero_2 : P w
  · rw [if_pos hMvPolynomialEqZero_2, if_pos (hP w hMvPolynomialEqZero_2)]
  · rw [if_neg hMvPolynomialEqZero_2]
    split_ifs
    · exact hLogBound_38 w
    · exact le_rfl

end Corollaries.LogCotangent.AevalMvPowerSeriesTheory
