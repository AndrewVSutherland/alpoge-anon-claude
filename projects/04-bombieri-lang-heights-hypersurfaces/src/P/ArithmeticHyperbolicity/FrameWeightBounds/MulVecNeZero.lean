import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.SuccInjToConeTheory

open ConjTransposeContDiffTheory

variable {N n : ℕ}

theorem mvPolynomialIdentity_5 {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (a : ℂ)
    (y : Space N) : MvPolynomial.eval (a • y) P = a ^ e * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdegImpl]
  ring

theorem mulVecNeZero_2 (hclosedInProof_3 : ConeIsCompactCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {R e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.IsHomogeneousPtsCondition δ φ e σ c) {T : ℝ} {X : ℂ → Space N} {B : ℂ → Fin n → Space N}
    {L : ℂ → Fin (n + 1) → Space N} (hX : C.EqnCondition_2 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {w : Fin n → ℂ} (hw : w ≠ 0) : (imLmEqReLm σ L X z).mulVec w ≠ 0 := by
  intro h0
  apply hw
  have hframe := (hX.1 z hz).1
  have hSpanGtWithLp := (hX.1 z hz).2
  have hy : X z ∈ C.pts := hframe.1
  have hpos : 0 < detIdentity (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (detIdentity (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have evalEqNatDegree := ((hclosedInProof_3 N n C.toCone).2.2 (X z) hy).1 a ha0
  have hnorm : detIdentity (a • X z) = 1 := by
    simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have hcert := hc.2 (a • X z) evalEqNatDegree.1 hnorm
  set ℓ : Space N := ∑ b, w b • L z b.succ with hℓ
  have hElim : ∀ v : Space N, ℓ ⬝ᵥ v = ∑ b, w b * (L z b.succ ⬝ᵥ v) := by
    intro v
    simp only [hℓ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  have hσ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (a • X z) (σ i l)) = 0 := by
    intro i
    have hscImpl : (fun l => MvPolynomial.eval (a • X z) (σ i l)) = a ^ e • fun l => MvPolynomial.eval (X z) (σ i l) :=
      funext fun l => mvPolynomialIdentity_5 (hc.1 i l) a (X z)
    rw [hscImpl, dotProduct_smul, hElim]
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, imLmEqReLm, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [dotProduct, smul_eq_mul]
    rw [show (∑ b, w b * ∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) =
      ∑ b, (∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) * w b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, hi, mul_zero]
  let f : Space N →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun u v => dotProduct_add ℓ u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  have hkerImpl : ∀ V, C.EqnCondition (a • X z) V → ℓ ⬝ᵥ V = 0 := by
    intro V hV
    have hmem := hcert.2.1 V hV
    have hle : Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (a • X z) (σ i l)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v ⟨i, hi⟩ => by
        rw [← hi]
        exact hσ i
    exact hle hmem
  funext b
  have hB : C.EqnCondition (X z) (B z b) := by
    have := hframe.2.1 b.succ
    simpa using this
  have h1 := hkerImpl (B z b) (evalEqNatDegree.2 _ hB)
  rw [hElim] at h1
  rw [Finset.sum_eq_single b] at h1
  · have hbbImpl := hSpanGtWithLp b.succ b.succ
    simp only [Fin.cons_succ, ite_true] at hbbImpl
    rw [hbbImpl, mul_one] at h1
    exact h1
  · intro b' _ hb'
    have hbbImpl := hSpanGtWithLp b'.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj, hb', ite_false] at hbbImpl
    rw [hbbImpl, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end Arithmetic.Hyperbolic.SuccInjToConeTheory
