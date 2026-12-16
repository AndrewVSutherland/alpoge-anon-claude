import P.MilnorWoodMethod.CoverReprojections.ValuationFrameCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
open Hyperbolic (Space detIdentity)

variable {n : ℕ}

private theorem evalGt_5 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Differentiable ℂ fun z : Space n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact Differentiable.fun_sum fun k _ =>
    ((differentiableGtMvPolynomial _).comp differentiable_fst).mul (differentiable_snd.pow k)

private theorem fderivEqDerivative (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (a : Space n) (s w : ℂ) :
    fderiv ℂ (fun z : Space n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2) (a, s) (0, w) =
      w * Q.derivative.eval₂ (MvPolynomial.eval a) s := by
  have h1 := (evalGt_5 Q (a, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))
  have h2 := (Q.map (MvPolynomial.eval a)).hasDerivAt s
  simp only [Polynomial.derivative_map, Polynomial.eval_map] at h2
  rw [← h1.unique h2, ← smul_eq_mul, ← map_smul]
  simp

theorem fderivNeZero {T : Space n → Space n} {ξ : Space n} (hT : DifferentiableAt ℂ T ξ)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
    (h₀ : ∀ j, ∀ᶠ ζ in 𝓝 ξ, (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j) = 0)
    (h₁ : ∀ j, (Q j).derivative.eval₂ (MvPolynomial.eval (T ξ)) (ξ j) ≠ 0) : (fderiv ℂ T ξ).det ≠ 0 := by
  intro hdetImpl
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdetImpl (LinearMap.ker_eq_bot'.2 fun v hvImpl => funext fun j => ?_)
  have hP : HasFDerivAt (fun ζ : Space n => (T ζ, ζ j))
      ((fderiv ℂ T ξ).prod (ContinuousLinearMap.proj j)) ξ := hT.hasFDerivAt.prodMk (hasFDerivAt_apply j ξ)
  have h0 : HasFDerivAt (fun ζ : Space n => (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j)) (0 : Space n →L[ℂ] ℂ) ξ :=
    (hasFDerivAt_const (0 : ℂ) ξ).congr_of_eventuallyEq (h₀ j)
  have h1 := HasFDerivAt.comp (f := fun ζ : Space n => (T ζ, ζ j)) ξ
    (evalGt_5 (Q j) (T ξ, ξ j)).hasFDerivAt hP
  have h2 := h1.unique h0
  have h3 := DFunLike.congr_fun h2 v
  have hv' : fderiv ℂ T ξ v = 0 := hvImpl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, hv',
    fderivEqDerivative, zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_right (h₁ j)

theorem matrixNeSubmodule {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : Fin n → X → ℂ} {h : X → ℂ}
    (sh : FderivMvPolynomialCondition) (al : AlgebraicImpl) (hU : U.IsConnectedCondition) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h)
    (hi : U.Indep f h) : ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ ∃ ξ ∈ O, h (σ ξ) ≠ 0 ∧
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det ≠ 0 := by
  have H : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) ≠ 0 := fun j => by
    simpa using (al n X U h hU hh).2 f _ (fun _ => 1) hf hi (mvPolynomialGt_3 (MvPolynomial.X j)) (cGt_2 1)
      (hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩)
  choose Q hQ hQ' using H
  have hp : ∀ j, U.MvPolynomialEvalCondition_3 fun x => U.p x j := fun j => by simpa using mvPolynomialGt_3 (U := U) (MvPolynomial.X j)
  choose N G hG hG' using fun j => evalGt_23 hf hh (hp j) (Q j).derivative
  obtain ⟨x₀, hx₀, h₀, -⟩ := hi 1 one_ne_zero
  obtain ⟨x, hx, hNeInProof⟩ := valueNeZero_221 sh hU (F := fun o : Option (Fin n) => o.elim h G)
    (fun o => by
      cases o with
      | none => exact hh.1
      | some j => exact (hG j).1)
    (fun o => by
      cases o with
      | none => exact ⟨x₀, hx₀, h₀⟩
      | some j =>
        obtain ⟨y, hy, hy0, hy'⟩ := hQ' j
        exact ⟨y, hy, (hG' j y hy hy0).trans_ne (mul_ne_zero (pow_ne_zero _ hy0) hy')⟩)
  obtain ⟨r, hr, σ, hσ, e⟩ := ballEqX sh hU.1 hx
  have hb := ball_mem_nhds (U.p x) hr
  have hx0 : h (σ (U.p x)) ≠ 0 := e.symm ▸ hNeInProof none
  have hd := (hh.1 _ _ hσ).differentiableAt hb
  refine ⟨_, σ, hσ, U.p x, mem_ball_self hr, hx0, fderivNeZero
    (differentiableAt_pi.2 fun i => ?_) Q (fun j => ?_) fun j => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (((hf i).1 _ _ hσ).differentiableAt hb).mul (hd.inv hx0)
  · filter_upwards [hb, hd.continuousAt.eventually_ne hx0] with ζ hζ h0
    simpa only [(hσ.2.2 ζ hζ).2] using hQ j _ (hσ.2.2 ζ hζ).1 h0
  · rw [e]
    exact right_ne_zero_of_mul ((hG' j x hx (hNeInProof none)).symm.trans_ne (hNeInProof (some j)))

end Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
