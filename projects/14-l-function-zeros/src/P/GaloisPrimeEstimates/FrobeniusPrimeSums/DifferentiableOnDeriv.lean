module

public import P.ClassFieldTheory.RiemannHypothesisReductions.HasZeroFreeRegularizedZetaContinuation
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ExistsHasDerivAt
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ExistsDifferentiableOn
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace ZeroFreeHalfPlane

open Complex Filter Topology Set NumberField

theorem differentiableOnDeriv (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    HasZeroFreeRegularizedZetaContinuation K (1 / 2) := by
  have hExpBound_9 := isOpenStrictBound_2 (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv hExpBound_9).sub hG
  obtain ⟨U, hU⟩ := existsHasDerivAt hφ
  set Ψ : ℂ → ℂ := fun w => log (w - 1) + P w + h w with hΨ
  have hIcoIdentity_3 : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have differentiableOnEqExp : HasDerivAt (fun t => log (t - 1)) (1 / (w - 1)) w :=
      ((hasDerivAt_id w).sub_const 1).clog hw1
    have hHEqEval : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (hExpBound_9.mem_nhds (by simp only [mem_ofPred_eq]; linarith))).hasDerivAt
    convert (differentiableOnEqExp.add (hP w hw)).add hHEqEval using 1
    ring
  have honeImpl := isOpenStrictBound_2 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (hIcoIdentity_3 w hw).differentiableAt).differentiableWithinAt
  have hD' : EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (hIcoIdentity_3 w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := honeImpl.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    simp only [h1, hΨ, hζ w hw, add_assoc, exp_add, exp_log hw0]

end ZeroFreeHalfPlane
