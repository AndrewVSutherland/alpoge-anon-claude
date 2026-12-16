import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Finrank
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.ExpBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt
import P.ArithmeticHyperbolicity.FrameWeightBounds.BallBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.FderivFunSumContDiffAtIdTheory_2

open Arithmetic.Hyperbolic.ConjTransposeContDiffTheory Arithmetic.Hyperbolic.StarEvalTheory Arithmetic.Hyperbolic.ContDiffOnPiStarNeZeroTheory ConjTransposeValueTheory

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffGt {k : ℕ} : ContDiff ℝ 2 (detIdentity : Space k → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem contDiffAtGtStar {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem contDiffAtGtMvPolynomial {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem contDiffAtGt_6 {k : ℕ} {f g : E → Space k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem contDiffAtGtDistBound {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → Space k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (hvImpl : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => distBound_4 (M y) (v y)) x := by
  unfold distBound_4
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => contDiffAtGtStar (contDiffAt_pi.1 hvImpl i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 hvImpl j)
  exact reCLM.contDiff.contDiffAt.comp x (contDiffAtGt_6 hs hm)

private theorem contDiffAtExpBound (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (expBound σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : Space N => fun i j => matrixInProof_115 c y i j) y :=
    ((contDiffOnGt c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hSubNeSubNeZero_9 : ∀ i j, ContDiffAt ℝ 2 (fun y => matrixInProof_115 c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : Space N => (detIdentity y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y contDiffGt.contDiffAt
  have hproj : ∀ l, ContDiffAt ℝ 2 (fun y : Space N => spaceInProof_3 y l) y := by
    intro l
    unfold spaceInProof_3
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (contDiffAtGtStar (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (arithmeticPos_2 hy).ne'
  unfold expBound
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => contDiffAtGtDistBound hSubNeSubNeZero_9 ?_) contDiffGt.contDiffAt (arithmeticPos_2 hy).ne'
  exact contDiffAt_pi.2 fun i => contDiffAtGt_6 (hproj l)
    (contDiffAt_pi.2 fun k => contDiffAtGtMvPolynomial _ contDiffAt_id)

private theorem contDiffAtGt_2 {f g : E → Space N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hNeInProof : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => measurableEqCons (f y) (g y)) x := by
  unfold measurableEqCons
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => contDiffAtGtStar (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((contDiffGt.contDiffAt.comp x hf).mul (contDiffGt.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAtGt_6 hs hg)))
    ((contDiffGt.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (arithmeticPos_2 hNeInProof).ne')

private theorem arithmeticHyperbolicEq (y V : Space N) (a : ℂ) : measurableEqCons y (a • V) = ‖a‖ ^ 2 * measurableEqCons y V := by
  unfold measurableEqCons detIdentity
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem fderivIdentity_12 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : fderivInProof (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, fderivInProof (f i) z 1 := by
  have logHeightLeFinrank : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  rw [logHeightLeFinrank.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem integrableOnGtFderiv {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => fderivInProof u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => fderivInProof u x 1) z := by
    unfold fderivInProof
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem ballBound_2 (hG : ClosedBallContDiffAtCondition) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (hinImpl : ∀ z ∈ ball (0 : ℂ) 1,
      detIdentity (X z) ^ β * expBound C.field h (X z) ≤ ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      detIdentity (X z) ^ β * expBound C.field h (X z) = ∑ j, measurableEqCons (X z) (sumEqRange C.field (X z) (finrankInProof_2 U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => measurableEqCons (X t) (t • sumEqRange C.field (X t) (finrankInProof_2 U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => ‖t‖ ^ 2 * (detIdentity (X t) ^ β * expBound C.field h (X t))) z 1 := by
  have hXne : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have hDerivativeIdentity_3 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hUdImpl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have hbdImpl : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • sumEqRange C.field (X t) (finrankInProof_2 U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold sumEqRange finrankInProof_2
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (contDiffAtGtMvPolynomial _ (hDerivativeIdentity_3 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (hUdImpl z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => measurableEqCons (X t) (t • sumEqRange C.field (X t) (finrankInProof_2 U c t j))) z :=
    fun j z hz => contDiffAtGt_2 (hDerivativeIdentity_3 z hz) (hbdImpl j z hz) (hXne z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      fderivInProof (fun t => ∑ j, measurableEqCons (X t) (t • sumEqRange C.field (X t) (finrankInProof_2 U c t j))) z 1 =
        ∑ j, fderivInProof (fun t => measurableEqCons (X t) (t • sumEqRange C.field (X t) (finrankInProof_2 U c t j))) z 1 := fun z hz =>
    fderivIdentity_12 Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrableOnGtFderiv (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine IsLocalMinOnHasFDerivWithinAtTheory.ballBound hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((contDiffGt.contDiffAt.comp z (hDerivativeIdentity_3 z hz)).pow β).mul
      ((contDiffAtExpBound C.field h (hXne z hz)).comp z (hDerivativeIdentity_3 z hz)))
  · simp only [arithmeticHyperbolicEq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hinImpl z hz) (sq_nonneg _)
  · simp only [arithmeticHyperbolicEq, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end Arithmetic.Hyperbolic.Log.FderivFunSumContDiffAtIdTheory_2
