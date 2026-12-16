import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.PolyIdentity
import P.ClassFieldTheory.LSeriesContinuation.OneLeCexp
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceLeR

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma countableInProof_23 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma sumIdentity_559 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma sumIdentity_440 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (sumIdentity_559 T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma volumeLtTop : volume (logSpaceInProof K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma evalIdentityTermGt (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (polyInProof_4 A y * cexpInProof A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [polyInProof_4, cexpInProof]
  · obtain ⟨v, hvImpl⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [cexpInProof, hA, ite_false]
    rw [Finset.prod_eq_zero hvImpl (by simp)]
    simp

private lemma continuousLogSpace_4 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (polyInProof_4 A y * cexpInProof A a (fun v ↦ t * expInProof_37 y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ infinitePlaceMult_6 y v := continuousLogSpace
  unfold polyInProof_4 cexpInProof expInProof_37
  fun_prop

open scoped Classical in
theorem subEqLogSpace (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in logSpaceInProof K,
      ‖w b * (polyInProof_4 A y * cexpInProof A (b : K) (fun v ↦ t * expInProof_37 y v))‖ₑ ≠ ⊤) :
    logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in logSpaceInProof K,
        w b * (polyInProof_4 A y * cexpInProof A (b : K) (fun v ↦ t * expInProof_37 y v)) := by
  have := countableInProof_23 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (polyInProof_4 A y * cexpInProof A a (fun v ↦ t * expInProof_37 y v)) with hF
  set μ := volume.restrict (logSpaceInProof K) with hμ
  have h0S : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : logSpaceExp (S : Set K) w A t = ∫ y in logSpaceInProof K, ∑' a : (S : Set K), F a y := by
    unfold logSpaceExp
    congr 1
    funext y
    rw [aevalIdentityEqCexp, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, polyInProof_4]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ evalIdentityTermGt w A y _
  have hL0Impl : ∫⁻ y in logSpaceInProof K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (volumeLtTop (K := K)).ne)
  have hLEqLog : ∑' a : (S : Set K), ∫⁻ y in logSpaceInProof K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [sumIdentity_440 (S : Set K) h0S (fun a ↦ ∫⁻ y in logSpaceInProof K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨hL0Impl, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (continuousLogSpace_4 w A t a).aestronglyMeasurable) hLEqLog]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in logSpaceInProof K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hLEqLog) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hLEqLog (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in logSpaceInProof K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in logSpaceInProof K, F 0 y = explicitBounds_12 K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, explicitBounds_12]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [sumIdentity_440 (S : Set K) h0S (fun a ↦ ∫ y in logSpaceInProof K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end LSeriesContinuation

end DeductionImpl
