import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.AnalyticAtSumConjCLETheory_2

open ConjTransposeContDiffTheory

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

theorem analyticOnNhdMemSphere {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ e σ c) {T : ℝ} {X : ℂ → Space N}
    {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N} (hX : C.EqnCondition_2 T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) :
    AnalyticOnNhd ℝ (valueConjTranspose σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (valueConjTranspose σ c L X z)).PosDef := by
  have hOneStrictBound_4 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have lamInProof_78 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hXc : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : Space N →L[ℂ] ℂ).analyticAt _).comp (hOneStrictBound_4 z hzcImpl)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : Space N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → Space N) →L[ℂ] Space N).analyticAt _).comp
          (lamInProof_78 z hzcImpl))).restrictScalars
    have hcoords : ∀ i a, AnalyticAt ℝ (fun t => imLmEqReLm σ L X t i a) z := fun i a => by
      simp only [imLmEqReLm, Matrix.of_apply, dotProduct]
      exact analyticAtGtSum_3 _ fun l _ => (hLc _ l).fun_mul (analyticAtGtMvPolynomial (g := fun m t => X t m) hXc (σ i l))
    have hContDiffEqContDiffId : AnalyticAt ℝ (fun t => ((detIdentity (X t) : ℝ) : ℂ)) z := by
      simp only [detIdentityEqStar_2]
      exact analyticAtGtSum_3 _ fun l _ => (hXc l).fun_mul (analyticAtGtStar_2 (hXc l))
    have hNeInProof : ((detIdentity (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have hptImpl : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((detIdentity (X t) : ℝ) : ℂ)) z := fun p =>
      ((hXc p.1).fun_mul (analyticAtGtStar_2 (hXc p.2))).fun_div hContDiffEqContDiffId hNeInProof
    have hcert : ∀ i k, AnalyticAt ℝ (fun t => matrixInProof_115 c (X t) i k) z := by
      intro i k
      have h := analyticAtGtMvPolynomial (g := fun p t => X t p.1 * star (X t p.2) / ((detIdentity (X t) : ℝ) : ℂ)) hptImpl (c i k)
      beta_reduce at h
      unfold matrixInProof_115
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [valueConjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analyticAtGtSum_3 _ fun k _ =>
      (analyticAtGtSum_3 _ fun i _ => (analyticAtGtStar_2 (hcoords i a)).fun_mul (hcert i k)).fun_mul (hcoords k b)
  · intro z hz
    have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z hzcImpl
    obtain ⟨_, hspanImpl, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have hCNotMemAdjoin : matrixInProof_115 c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [matrixInProof_115, h1 z hz]
    have hzeroImpl : ∀ w : Fin n → ℂ, (imLmEqReLm σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : Space N := ∑ a, w a • L z a.succ with contDiffAtInProof_19
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, imLmEqReLm, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [contDiffAtInProof_19, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have hSubmoduleSpan_4 : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.EqnCondition (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := hSubmoduleSpan_4 _ (hspanImpl _ htan)
      rw [contDiffAtInProof_19, sum_dotProduct] at h0
      have hSpanGtWithLp : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, hSpanGtWithLp, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (imLmEqReLm σ L X z).mulVec := by
      intro w w' h
      have := hzeroImpl (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hCNotMemAdjoin ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end Arithmetic.Hyperbolic.AnalyticAtSumConjCLETheory_2
