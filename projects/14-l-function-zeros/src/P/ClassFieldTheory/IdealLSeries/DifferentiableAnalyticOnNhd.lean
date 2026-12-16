import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.DifferentiableDedekindZetaCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem differentiableAnalyticOnNhd (hopenInProof : NumberFieldDifferentiableCondition_3) {K : Type} [Field K] [NumberField K]
    {c : NumberFieldToFunIdealModulusData K} {M : Type} [Field M] [NumberField M] (h : DifferentiableDedekindZetaCondition c M) : c.ArithmeticPlaneOcticCondition := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hAevalDistinct_2, hidImpl⟩ := h
  obtain ⟨Z, hZIdentity, hZeq, hZMemBall⟩ := hopenInProof M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs hfsImpl
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul hZIdentity)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have logHeightLeFinrank : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [hZeq t ht', hidImpl t ht', sub_self]
  have hzeroImpl := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) logHeightLeFinrank (Set.mem_univ s)
  simp only [Pi.zero_apply, hfsImpl, zero_mul, zero_sub, neg_eq_zero] at hzeroImpl
  have hZs : Z s = 0 := (mul_eq_zero.mp hzeroImpl).resolve_left (hAevalDistinct_2 s hs)
  exact hZMemBall s hs hZs

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
