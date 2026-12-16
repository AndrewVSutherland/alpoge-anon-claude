import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound

namespace DeductionImpl
namespace Core
namespace IsCompactContDiffCondition

open Complex Filter Topology MeasureTheory

private lemma valueEqZero_1382 (x : ℝ) (hx : 2 ≤ x) (t : ℝ)
    (ht : t ∉ Set.Icc (1 : ℝ) x) : coreInProof_35 x t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  unfold coreInProof_35
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; rcases ht with h | h <;> linarith)

private lemma continuousGtAdd_3 (x : ℝ) (hx : 2 ≤ x) :
    Continuous (fun t : ℝ => coreInProof_7 x (2 + t * I)) := by
  have hNeInProof : ∀ t : ℝ, (2 + t * I : ℂ) ≠ 0 ∧ (2 + t * I : ℂ) ≠ -1 := by
    intro t
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  have heq : (fun t : ℝ => coreInProof_7 x (2 + t * I)) = fun t : ℝ =>
      (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ ((2 + t * I) + 1) + (x : ℂ) ^ ((2 + t * I) + 1)) /
        ((2 + t * I) * ((2 + t * I) + 1)) := by
    funext t
    exact powIdentity_54 x hx _ (hNeInProof t).1 (hNeInProof t).2
  rw [heq]
  have hc : Continuous (fun t : ℝ => (2 + t * I : ℂ) + 1) := by fun_prop
  have hx0 : (x : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine Continuous.div ?_ ?_ ?_
  · refine Continuous.add (Continuous.sub continuous_const
      (Continuous.mul continuous_const (hc.const_cpow (Or.inl two_ne_zero)))) ?_
    exact hc.const_cpow (Or.inl hx0)
  · fun_prop
  · intro t
    refine mul_ne_zero (hNeInProof t).1 ?_
    intro h
    have := congrArg Complex.re h
    norm_num at this

theorem integrableGtAdd (x : ℝ) (hx : 2 ≤ x) : Integrable (fun t : ℝ => coreInProof_7 x (2 + t * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ 3 + 9 * x))
    (continuousGtAdd_3 x hx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have := normLePow_7 x hx t
  rw [div_eq_mul_inv] at this
  exact this

private lemma mellinIdentity (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    mellin (fun t : ℝ => ((coreInProof_35 x t : ℝ) : ℂ)) s = coreInProof_7 x s := by
  unfold mellin coreInProof_7
  rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t (ht : t ∈ Set.Ioc (1 : ℝ) x) => (show (0 : ℝ) < t from lt_trans one_pos ht.1))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [smul_eq_mul]
    ring
  · intro t ht
    have h0 : coreInProof_35 x t = 0 := by
      have hn : ¬ (1 < t ∧ t ≤ x) := ht.2
      unfold coreInProof_35
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact hn ⟨by linarith, by linarith⟩)
    simp [h0]

theorem integralEqMul_3 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(2 + t * I)) * coreInProof_7 x (2 + t * I) = 2 * Real.pi * (coreInProof_35 x u : ℂ) := by
  have hcont : Continuous (fun t : ℝ => ((coreInProof_35 x t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuousInProof_29 x hx)
  have hf : MellinConvergent (fun t : ℝ => ((coreInProof_35 x t : ℝ) : ℂ)) ((2 : ℝ) : ℂ) := by
    unfold MellinConvergent
    have hfunImpl : (fun t : ℝ => (t : ℂ) ^ (((2 : ℝ) : ℂ) - 1) • ((coreInProof_35 x t : ℝ) : ℂ)) =
        fun t : ℝ => (t : ℂ) * ((coreInProof_35 x t : ℝ) : ℂ) := by
      funext t
      norm_num
    rw [hfunImpl]
    refine Integrable.integrableOn ?_
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := x)) fun t ht => ?_
    simp [valueEqZero_1382 x hx t ht]
  have hFf : VerticalIntegrable (mellin (fun t : ℝ => ((coreInProof_35 x t : ℝ) : ℂ))) 2 := by
    unfold VerticalIntegrable
    simp only [mellinIdentity x hx, Complex.ofReal_ofNat]
    exact integrableGtAdd x hx
  have key := mellinInv_mellin_eq 2 (fun t : ℝ => ((coreInProof_35 x t : ℝ) : ℂ)) hu hf hFf
    hcont.continuousAt
  simp only [mellinInv, mellinIdentity x hx, Complex.ofReal_ofNat, smul_eq_mul,
    Complex.real_smul] at key
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero two_ne_zero this
  rw [← key]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hπ, one_mul]

end IsCompactContDiffCondition
end Core
end DeductionImpl
