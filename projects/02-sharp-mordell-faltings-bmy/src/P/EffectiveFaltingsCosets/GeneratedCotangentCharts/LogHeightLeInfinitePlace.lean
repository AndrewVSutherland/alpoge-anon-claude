module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl

private lemma valuePos_236 {F β : Type} [Field F] [Finite β] {x : β → F} (hx : x ≠ 0)
    (v : AbsoluteValue F ℝ) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact (v.pos hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)

theorem finitePlaceGtLog_3 {F β : Type} [Field F] [NumberField F] [Finite β]
    (x : β → F) : (fun w : FinitePlace F => Real.log (⨆ i, w.1 (x i))).HasFiniteSupport := by
  have hfin : (⋃ j : {j // x j ≠ 0}, (fun w : FinitePlace F => w.1 (x j)).mulSupport).Finite :=
    Set.finite_iUnion fun j => FinitePlace.hasFiniteMulSupport j.2
  refine hfin.subset fun w hw => ?_
  by_contra hout
  apply hw
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp only [Real.iSup_of_isEmpty, Real.log_zero]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.1 (x i))
  change Real.log (⨆ i, w.1 (x i)) = 0
  rw [← hi]
  by_cases h0 : x i = 0
  · simp [h0]
  · have h1 : w.1 (x i) = 1 := by
      by_contra hNeInProof
      exact hout (Set.mem_iUnion.mpr ⟨⟨i, h0⟩, hNeInProof⟩)
    simp [h1]

theorem logHeightEqInfinitePlace_2 {F β : Type} [Field F] [NumberField F] [Finite β]
    {x : β → F} (hx : x ≠ 0) :
    logHeight x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (x i)) +
      ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (x i)) := by
  have hpos := valuePos_236 hx
  have hfin : 0 < ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) :=
    finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun w => hpos w.1
  have hinf : 0 < ∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hpos w.1) _
  have hh : mulHeight x = (∏ w : InfinitePlace F, (⨆ i, w.1 (x i)) ^ w.mult) *
      ∏ᶠ w : FinitePlace F, ⨆ i, w.1 (x i) := NumberField.mulHeight_eq hx
  rw [logHeight_eq_log_mulHeight, hh, Real.log_mul hinf.ne' hfin.ne',
    Real.log_prod fun w _ => (pow_pos (hpos w.1) _).ne',
    Real.log_finprod (f := fun w : FinitePlace F => ⨆ i, w.1 (x i)) fun w => hpos w.1]
  simp only [Real.log_pow]

private lemma infinitePlaceEqZero_14 {F : Type} [Field F] [NumberField F] {t : F} (ht : t ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w.1 t) +
      ∑ᶠ w : FinitePlace F, Real.log (w.1 t) = 0 := by
  have h := logHeightEqInfinitePlace_2 (x := fun _ : Unit => t) (Function.ne_iff.mpr ⟨(), ht⟩)
  simpa only [logHeight_eq_zero_of_subsingleton, ciSup_const, eq_comm] using h

theorem logHeightLeInfinitePlace_2 {F : Type} [Field F] [NumberField F] {β ι : Type} [Finite β]
    [Finite ι] (x : β → F) (γ : ι → F) (t : F) (hx : x ≠ 0) (hγ : γ ≠ 0) (ht : t ≠ 0) (a a' b : ℝ)
    (Y c : AbsoluteValue F ℝ → ℝ)
    (hloc : ∀ v : AbsoluteValue F ℝ,
      a * Real.log (⨆ i, v (x i)) + a' * Real.log (⨆ i, v (γ i)) + b * Real.log (v t) ≤ Y v + c v)
    (hY : (Function.support fun w : FinitePlace F => Y w.1).Finite)
    (hc : (Function.support fun w : FinitePlace F => c w.1).Finite) :
    a * logHeight x + a' * logHeight γ ≤
      ∑ w : InfinitePlace F, w.mult * (Y w.1 + c w.1) +
        ∑ᶠ w : FinitePlace F, (Y w.1 + c w.1) := by
  set absoluteValueLog_2 : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (x i))
  set absoluteValueLog : AbsoluteValue F ℝ → ℝ := fun v => Real.log (⨆ i, v (γ i))
  set hLogLeMul : AbsoluteValue F ℝ → ℝ := fun v => Real.log (v t) with hLogBound_37
  have hFinitePlaceIdentity : (fun w : FinitePlace F => a * absoluteValueLog_2 w.1).HasFiniteSupport :=
    (finitePlaceGtLog_3 x).subset fun w hw => right_ne_zero_of_mul hw
  have hFinitePlaceIdentity_23 : (fun w : FinitePlace F => a' * absoluteValueLog w.1).HasFiniteSupport :=
    (finitePlaceGtLog_3 γ).subset fun w hw => right_ne_zero_of_mul hw
  have hFinitePlaceEqBy_2 : (fun w : FinitePlace F => b * hLogLeMul w.1).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport ht).subset fun w hw h1 => hw ?_
    simp only [hLogBound_37, ← FinitePlace.coe_apply, h1, Real.log_one, mul_zero]
  have hFinitePlaceIdentity_15 : (fun w : FinitePlace F => a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1).HasFiniteSupport :=
    (hFinitePlaceIdentity.union hFinitePlaceIdentity_23).subset (Function.support_add _ _)
  have hFinitePlaceIdentity_21 :
      (fun w : FinitePlace F => a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1 + b * hLogLeMul w.1).HasFiniteSupport :=
    (hFinitePlaceIdentity_15.union hFinitePlaceEqBy_2).subset (Function.support_add _ _)
  have hFinitePlaceIdentity_17 : (fun w : FinitePlace F => Y w.1 + c w.1).HasFiniteSupport :=
    (hY.union hc).subset (Function.support_add _ _)
  have orderInProof_9 : ∑ᶠ w : FinitePlace F, (a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1 + b * hLogLeMul w.1) =
      a * ∑ᶠ w : FinitePlace F, absoluteValueLog_2 w.1 + a' * ∑ᶠ w : FinitePlace F, absoluteValueLog w.1 +
        b * ∑ᶠ w : FinitePlace F, hLogLeMul w.1 := by
    rw [finsum_add_distrib hFinitePlaceIdentity_15 hFinitePlaceEqBy_2, finsum_add_distrib hFinitePlaceIdentity hFinitePlaceIdentity_23, mul_finsum, mul_finsum,
      mul_finsum]
  have hInfinitePlaceIdentity_17 :
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1 + b * hLogLeMul w.1) =
      a * ∑ w : InfinitePlace F, (w.mult : ℝ) * absoluteValueLog_2 w.1 +
        a' * ∑ w : InfinitePlace F, (w.mult : ℝ) * absoluteValueLog w.1 +
          b * ∑ w : InfinitePlace F, (w.mult : ℝ) * hLogLeMul w.1 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hprodImpl := infinitePlaceEqZero_14 (F := F) ht
  have key : a * logHeight x + a' * logHeight γ =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1 + b * hLogLeMul w.1) +
        ∑ᶠ w : FinitePlace F, (a * absoluteValueLog_2 w.1 + a' * absoluteValueLog w.1 + b * hLogLeMul w.1) := by
    rw [logHeightEqInfinitePlace_2 hx, logHeightEqInfinitePlace_2 hγ]
    linear_combination (-b) * hprodImpl - hInfinitePlaceIdentity_17 - orderInProof_9
  rw [key]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum hFinitePlaceIdentity_21 hFinitePlaceIdentity_17 fun w => hloc w.1)
  exact mul_le_mul_of_nonneg_left (hloc w.1) (Nat.cast_nonneg _)

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
