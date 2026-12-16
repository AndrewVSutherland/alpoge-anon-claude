import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt
import P.ArithmeticHyperbolicity.FrameWeightBounds.MulVecNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.ToConeAbsInvTheory

open ConjTransposeContDiffTheory

variable {N n R : ℕ}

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

theorem eqnConditionGtMvPolynomial {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hclosedInProof_3 : ConeIsCompactCondition) (hc : C.IsHomogeneousPtsCondition δ φ e σ c) :
    ∀ y ∈ C.pts, ∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, hnuImpl⟩ := detIdentityEqOne_2 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.pts := (((hclosedInProof_3 N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu hnuImpl).1 i
  have hrrImpl : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have intermediateFieldAdjoin_54 := (((hclosedInProof_3 N n C.toCone).2.2 _ hu).1 _ hrrImpl).2 _ htu
  have hyuImpl : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hyuImpl] at intermediateFieldAdjoin_54
  intro j
  have h := intermediateFieldAdjoin_54 j
  simp only [SuccInjToConeTheory.mvPolynomialIdentity_5 (hc.1 i _)] at h
  have hpowImpl : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (evalLeUniv (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left hpowImpl

theorem matrixPosDef_13 (hclosedInProof_3 : ConeIsCompactCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.IsHomogeneousPtsCondition δ φ e σ c) {T : ℝ} {X : ℂ → Space N} {B : ℂ → Fin n → Space N}
    {L : ℂ → Fin (n + 1) → Space N} (hX : C.EqnCondition_2 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (valueConjTranspose σ c L X z)).PosDef := by
  have hy : X z ∈ C.pts := (hX.1 z hz).1.1
  obtain ⟨r, hr, hnuImpl⟩ := detIdentityEqOne_2 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.pts := (((hclosedInProof_3 N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu hnuImpl).2.2.1
  have hCNotMemAdjoin : matrixInProof_115 c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← ContDiffOnPiStarNeZeroTheory.keyStarEq c hr0 (X z), ContDiffOnPiStarNeZeroTheory.matrixIdentity_235 c hnuImpl]
  have hinj : Function.Injective (imLmEqReLm σ L X z).mulVec := by
    intro w w' h
    by_contra hNeInProof
    exact SuccInjToConeTheory.mulVecNeZero_2 hclosedInProof_3 hc hX hz (sub_ne_zero.mpr hNeInProof)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hCNotMemAdjoin ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end Arithmetic.Hyperbolic.ToConeAbsInvTheory
