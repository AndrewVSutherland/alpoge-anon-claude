import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.ToConeComplexOrderTheory_2

open Arithmetic.Hyperbolic.ConjTransposeContDiffTheory Arithmetic.Hyperbolic.ContDiffOnPiStarNeZeroTheory

variable {N n : ℕ}

theorem ptsLeFderiv (fderivInProof_19 : DepLamAllDepData) (hclosedInProof_3 : ConeIsCompactCondition) (toConeInProof : SpaceContDiffOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ h) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → Space N) (η : ℂ → Space C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.pts →
        -(β : ℝ) * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (matrixInProof_115 h (X t)) (η t))) z 1 := by
  set K : Set (Space N) := {y ∈ C.pts | detIdentity y = 1} with hLogIdentity_4
  have hK : IsCompact K := (hclosedInProof_3 N n C.toCone).1
  have h0 : (0 : Space N) ∉ K := fun h => h.1.1 rfl
  have hdInProof : ∀ y ∈ K, (Matrix.of ((fun y : Space N => fun i j => matrixInProof_115 h y i j) y)).PosDef := by
    intro y hy
    have hy' := (hc y hy.1 hy.2).1
    have he : Matrix.of ((fun y : Space N => fun i j => matrixInProof_115 h y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j) := by
      rw [← matrixIdentity_235 h hy.2]
      rfl
    rw [he]
    exact hy'
  have evalEqNatDegree : ∀ (a : ℂ) (y : Space N), a ≠ 0 →
      (fun y : Space N => fun i j => matrixInProof_115 h y i j) (a • y) = (fun y : Space N => fun i j => matrixInProof_115 h y i j) y := by
    intro a y ha
    simp only [keyStarEq h ha y]
  obtain ⟨b, hb, hB⟩ := toConeInProof N C.R (fun y => fun i j => matrixInProof_115 h y i j) K (contDiffOnGt h) evalEqNatDegree hK h0 hdInProof
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη hPowEqDivMulCancel hValueEqZero_22 => ?_⟩
  refine le_trans (b := -b * measurableEqCons (X z) (deriv X z)) ?_ ?_
  · have hf : 0 ≤ measurableEqCons (X z) (deriv X z) := (((fderivInProof_19 N 0).2 (X z) hValueEqZero_22.1).2 (deriv X z)).2.1
    have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
    nlinarith
  have hpos : 0 < detIdentity (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hValueEqZero_22.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (detIdentity (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((hclosedInProof_3 N n C.toCone).2.2 (X z) hValueEqZero_22).1 a ha0 |>.1, ?_⟩
    simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη hPowEqDivMulCancel ⟨a, hmem⟩

end Arithmetic.Hyperbolic.Log.ToConeComplexOrderTheory_2
