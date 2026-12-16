import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.ExpBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.MBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt
import P.ArithmeticHyperbolicity.FrameWeightBounds.DerivLeFderiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.FderivConstSmulFderivConstMulTheory_2

open ConjTransposeContDiffTheory StarEvalTheory

variable {N n R : ℕ}


private theorem analyticAtGtMvPolynomial {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem analyticAtGtDet_2 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem analyticAtGt_11 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analyticAtGtDet_2 h).inv hd).mul (analyticAtGtDet_2 fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem contDiffGt {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (detIdentity : Space k → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem arithmeticPos_2 {k : ℕ} {v : Space k} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem distBoundIdentity_3 {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Space k) : distBound_4 (S.conjTranspose * M * S) x = distBound_4 M (S.mulVec x) := by
  unfold distBound_4
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem distBoundEqDetIdentity {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : Space k) :
    distBound_4 (U.conjTranspose * U) x = detIdentity (U.mulVec x) := by
  have h := distBoundIdentity_3 U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold distBound_4 detIdentity
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem distBoundPos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : Space k} (hx : x ≠ 0) :
    0 < distBound_4 M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem addIdentity_29 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    fderivInProof (fun x => u x + w x) z 1 = fderivInProof u z 1 + fderivInProof w z 1 := by
  have logHeightLeFinrank : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x tendstoAtTop_26 hwx
    exact fderiv_add (tendstoAtTop_26.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDistBound_9 : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  rw [logHeightLeFinrank.fderiv_eq, fderiv_add hdu hDistBound_9]
  simp only [add_apply]
  ring

private theorem mulIdentity_61 (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    fderivInProof (fun x => a * u x) z 1 = a * fderivInProof u z 1 := by
  have logHeightLeFinrank : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x tendstoAtTop_26
    exact fderiv_const_mul (tendstoAtTop_26.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  rw [logHeightLeFinrank.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem contDiffAtGtDistBound {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Space k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (hvImpl : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => distBound_4 (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (hvImpl i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (hvImpl j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem ptsLeFderiv (fderivInProof_19 : DepLamAllDepData) (hclosedInProof_3 : ConeIsCompactCondition) (toConeInProof : SpaceContDiffOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → Space N) (η : ℂ → Space R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.pts →
        -(β : ℝ) * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (matrixInProof_115 c (X t)) (η t))) z 1 := by
  obtain ⟨b, hb0Impl, hb⟩ := ToConeComplexOrderTheory.derivLeFderiv hclosedInProof_3 toConeInProof hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη hValueNonneg_21 hValueEqZero_22 => le_trans ?_ (hb X η z hX hη hValueNonneg_21 hValueEqZero_22)⟩
  have hf : 0 ≤ measurableEqCons (X z) (deriv X z) := (((fderivInProof_19 N 0).2 (X z) hValueEqZero_22.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem detIdentityBound_2 (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → Space N) (η : ℂ → Space R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.pts →
        -(β : ℝ) * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (matrixInProof_115 c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → Space N} {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N}
    (hX : C.EqnCondition_2 T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (valueConjTranspose σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (hdetImpl : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (hSphereMembership_3 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      detIdentity (X z) ^ β * distBound_4 (Matrix.of (valueConjTranspose σ c L X z)) w ≤ detIdentity ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [distBound_4, detIdentity]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (hdetImpl t ht)
  set V : Space n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → Space R := fun t => (imLmEqReLm σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have hpts : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.pts := fun t ht => (hX.1 t ht).1.1
  have hXne : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (hpts t ht).1
  have hContDiffEqContDiffId : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < detIdentity (X t) := fun t ht => arithmeticPos_2 (hXne t ht)
  have hMatrixDistinct_2 : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, distBound_4 (matrixInProof_115 c (X t)) (η t) =
      distBound_4 (Matrix.of (valueConjTranspose σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (distBoundIdentity_3 _ _ _).symm
  have hCastPosIdentity : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < distBound_4 (matrixInProof_115 c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact distBoundPos (hpd t ht) (hMatrixDistinct_2 t ht)
  have hAnalyticOnNhdIdentity_3 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have hAnalyticAtEqAnalyticAtConst : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have hUe : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have hAnalyticAtEqBy_6 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, imLmEqReLm, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (analyticAtGt_11 (hUe t ht) (hdetImpl t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hAnalyticAtEqAnalyticAtConst t ht) a.succ) k).mul (analyticAtGtMvPolynomial (hAnalyticOnNhdIdentity_3 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (hAnalyticOnNhdIdentity_3 t ht).contDiffAt.restrict_scalars ℝ
  have hqCImpl : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => distBound_4 (matrixInProof_115 c (X s)) (η s)) t := by
    intro t ht
    have hcert : ContDiffAt ℝ ∞ (fun s => fun i j => matrixInProof_115 c (X s) i j) t :=
      ((ContDiffOnPiStarNeZeroTheory.contDiffOnGt c).contDiffAt (isOpen_compl_singleton.mem_nhds (hXne t ht))).comp t (hXC t ht)
    refine (contDiffAtGtDistBound (M := fun s => matrixInProof_115 c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 hcert i) j)
      fun i => contDiffAt_pi.1 ((hAnalyticAtEqBy_6 t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have hnCImpl : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => detIdentity (X s)) t := fun t ht =>
    contDiffGt.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (distBound_4 (matrixInProof_115 c (X s)) (η s)) + (β : ℝ) * Real.log (detIdentity (X s)) with hu
  have hContDiffAtIdentity_4 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((hqCImpl t ht).log (hCastPosIdentity t ht).ne').add (contDiffAt_const.mul ((hnCImpl t ht).log (hContDiffEqContDiffId t ht).ne'))
  have hBallMembership_4 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ fderivInProof u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (hqCImpl t ht').log (hCastPosIdentity t ht').ne'
    have h2 := (hnCImpl t ht').log (hContDiffEqContDiffId t ht').ne'
    rw [hu, addIdentity_29 h1 (contDiffAt_const.mul h2), mulIdentity_61 _ h2]
    have differentiableOnEqExp : fderivInProof (fun s => Real.log (detIdentity (X s))) t 1 = measurableEqCons (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : Space N => Real.log (detIdentity y)) (X t) :=
        contDiffGt.contDiffAt.log (hContDiffEqContDiffId t ht').ne'
      have h3 := hL.2.1 ℂ (Space N) (fun y => Real.log (detIdentity y)) X t 1 hf (hAnalyticOnNhdIdentity_3 t ht')
      rw [show (fun s => Real.log (detIdentity (X s))) = (fun y : Space N => Real.log (detIdentity y)) ∘ X from rfl, h3]
      exact (((fderivInProof_19 N 0).2 (X t) (hXne t ht')).2 (deriv X t)).1
    rw [differentiableOnEqExp]
    have hValueNonneg_21 : η t ≠ 0 := by
      intro h0
      have h4 := hCastPosIdentity t ht'
      rw [h0] at h4
      simp [distBound_4] at h4
    have h5 := hβ X η t (hAnalyticOnNhdIdentity_3 t ht') (hAnalyticAtEqBy_6 t ht') hValueNonneg_21 (hpts t ht')
    linarith
  have hbdImpl : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (detIdentity V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← hSphereMembership_3 t ht, distBoundEqDetIdentity, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := CircleAverageMonoOnOfLeCircleOneImTheory.mBound_9 hL hG hContDiffAtIdentity_4 hBallMembership_4 hbdImpl z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := hCastPosIdentity z₀ hz₀
  rw [hqz] at hpos
  have hmax' : Real.log (distBound_4 (Matrix.of (valueConjTranspose σ c L X z₀)) w) + (β : ℝ) * Real.log (detIdentity (X z₀)) ≤
      Real.log (detIdentity V) := by
    have h6Impl : u z₀ = Real.log (distBound_4 (matrixInProof_115 c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (detIdentity (X z₀)) := rfl
    rw [h6Impl, hqz] at hmax
    exact hmax
  have hENNRealIdentity_2 : 0 < detIdentity V := arithmeticPos_2 hV0
  have hpowImpl : 0 < detIdentity (X z₀) ^ β := pow_pos (hContDiffEqContDiffId z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' hpowImpl.ne'] at hmax'
  have h7 := (Real.log_le_log_iff (mul_pos hpos hpowImpl) hENNRealIdentity_2).1 hmax'
  linarith

end Arithmetic.Hyperbolic.FderivConstSmulFderivConstMulTheory_2
