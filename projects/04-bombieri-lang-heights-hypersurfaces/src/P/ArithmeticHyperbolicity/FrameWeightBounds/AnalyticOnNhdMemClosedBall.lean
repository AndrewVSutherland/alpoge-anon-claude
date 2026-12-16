import P.ArithmeticHyperbolicity.FrameWeightBounds.Finrank
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.AnalyticAtSumConjCLETheory

open Arithmetic.Hyperbolic.ConjTransposeContDiffTheory (matrixInProof_115)
open Arithmetic.Hyperbolic.ContDiffOnPiStarNeZeroTheory Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory

variable {N n : ℕ}

private theorem analyticAtGtStar_2 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem analyticAtGtSum_3 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem analyticAtGtMvPolynomial {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem detIdentityEqStar_2 (y : Space N) : ((detIdentity y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [detIdentity, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem normIdentity_3 (a : ℂ) (y : Space N) : detIdentity (a • y) = ‖a‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem detIdentityEqOne_2 {y : Space N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ detIdentity (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := arithmeticPos_2 hy
  refine ⟨Real.sqrt (detIdentity y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [normIdentity_3, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem injectiveValue {C : Pair N n} {T : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (imLmEqReLm C.value L X z).mulVec := by
  have hzeroImpl : ∀ w : Fin n → ℂ, (imLmEqReLm C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : Space C.P := ∑ a, w a • L z a.succ with contDiffAtInProof_19
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, imLmEqReLm, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [contDiffAtInProof_19, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have hCombIdentity : ℓ ⬝ᵥ sumEqRange C.value (X z) (c z b) = 0 := by
      simp only [sumEqRange, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hSpanGtWithLp : ∀ a, L z a.succ ⬝ᵥ sumEqRange C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.finrankEqLogHeight, Fin.succ_inj] using h
    rw [contDiffAtInProof_19, sum_dotProduct] at hCombIdentity
    simp only [smul_dotProduct, hSpanGtWithLp, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hCombIdentity
    simpa using hCombIdentity
  intro w w' h
  have := hzeroImpl (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem analyticOnNhdMemClosedBall (hclosedInProof_3 : ConeIsCompactCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ h) {T : ℝ}
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {L : ℂ → Fin (n + 1) → Space C.P} (hX : C.ClosedBallPtsCondition T X c L) :
    AnalyticOnNhd ℝ (valueConjTranspose C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (valueConjTranspose C.value h L X z)).PosDef := by
  have hOneStrictBound_4 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have lamInProof_78 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hXc : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space N →L[ℂ] ℂ).analyticAt _).comp (hOneStrictBound_4 z hzcImpl)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space C.P) →L[ℂ] Space C.P).analyticAt _).comp
          (lamInProof_78 z hzcImpl))).restrictScalars
    have hcoords : ∀ i a, AnalyticAt ℝ (fun t => imLmEqReLm C.value L X t i a) z := fun i a => by
      simp only [imLmEqReLm, Matrix.of_apply, dotProduct]
      exact analyticAtGtSum_3 _ fun l _ =>
        (hLc _ l).fun_mul (analyticAtGtMvPolynomial (g := fun m t => X t m) hXc (C.value i l))
    have hContDiffEqContDiffId : AnalyticAt ℝ (fun t => ((detIdentity (X t) : ℝ) : ℂ)) z := by
      simp only [detIdentityEqStar_2]
      exact analyticAtGtSum_3 _ fun l _ => (hXc l).fun_mul (analyticAtGtStar_2 (hXc l))
    have hNeInProof : ((detIdentity (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (arithmeticPos_2 (hX.1 z hzcImpl).1.1).ne'
    have hptImpl : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((detIdentity (X t) : ℝ) : ℂ)) z := fun p =>
      ((hXc p.1).fun_mul (analyticAtGtStar_2 (hXc p.2))).fun_div hContDiffEqContDiffId hNeInProof
    have hcert : ∀ i k, AnalyticAt ℝ (fun t => matrixInProof_115 h (X t) i k) z := by
      intro i k
      have h := analyticAtGtMvPolynomial (g := fun p t => X t p.1 * star (X t p.2) / ((detIdentity (X t) : ℝ) : ℂ)) hptImpl (h i k)
      beta_reduce at h
      unfold matrixInProof_115
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [valueConjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analyticAtGtSum_3 _ fun k _ =>
      (analyticAtGtSum_3 _ fun i _ => (analyticAtGtStar_2 (hcoords i a)).fun_mul (hcert i k)).fun_mul (hcoords k b)
  · intro z hz
    have hy : X z ∈ C.pts := (hX.1 z hz).1
    obtain ⟨r, hr, hnuImpl⟩ := detIdentityEqOne_2 hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.pts := (((hclosedInProof_3 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu hnuImpl).1
    have hCNotMemAdjoin : matrixInProof_115 h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← keyStarEq h hr0 (X z), matrixIdentity_235 h hnuImpl]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hCNotMemAdjoin ▸ hpos) (injectiveValue hX hz)
    convert hP using 1
    ext a b
    rfl

end Arithmetic.Hyperbolic.Log.AnalyticAtSumConjCLETheory
