import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_21.OfRealCLMApplyContinuousOnFderivOfTheory

open Arithmetic.Hyperbolic

variable {n : ℕ}

theorem valueNonneg_9 (v : Space n) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem detIdentityIdentity_11 (c : ℝ) (w : Space n) : detIdentity (fun j => (c : ℂ) * w j) = c ^ 2 * detIdentity w := by
  unfold detIdentity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem contDiffGt : ContDiff ℝ ∞ (detIdentity : Space n → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem addIdentity_29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (fun z => f z + g z) y v = fderivInProof f y v + fderivInProof g y v := by
  have logHeightLeFinrank : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgzImpl
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hgzImpl.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [logHeightLeFinrank.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem mulIdentity_692 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    endInProof_2 (fun z => (χ (f z) : ℂ)) y v = c * endInProof_2 (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold endInProof_2
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem continuousOnGtDetIdentity {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {f : Space n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => detIdentity fun j => endInProof_2 f y (tendstoGtAtTop_3 j)) Ω ∧
      ContinuousOn (fun y => detIdentity fun j => fderivInProof_2 f y (tendstoGtAtTop_3 j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv (by simp)
  have hvImpl : ∀ w : Space n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold detIdentity endInProof_2 fderivInProof_2
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((hvImpl _).sub (continuousOn_const.mul (hvImpl _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((hvImpl _).add (continuousOn_const.mul (hvImpl _))).div_const 2).norm).pow 2

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_21.OfRealCLMApplyContinuousOnFderivOfTheory
