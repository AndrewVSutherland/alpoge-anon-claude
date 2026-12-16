import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.ToConeComplexOrderTheory

open ConjTransposeContDiffTheory ContDiffOnPiStarNeZeroTheory

variable {N n : ℕ}

theorem derivLeFderiv (hclosedInProof_3 : ConeIsCompactCondition) (hLog : SpaceContDiffOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ e σ c) :
    ∃ b ≥ 0, ∀ (X : ℂ → Space N) (η : ℂ → Space R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
      X z ∈ C.pts → -b * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (matrixInProof_115 c (X t)) (η t))) z 1 := by
  set K : Set (Space N) := {y ∈ C.pts | detIdentity y = 1} with hLogIdentity_4
  have hK : IsCompact K := (hclosedInProof_3 N n C.toCone).1
  have h0 : (0 : Space N) ∉ K := fun h => h.1.1 rfl
  have hdInProof : ∀ y ∈ K, (Matrix.of ((fun y : Space N => fun i j => matrixInProof_115 c y i j) y)).PosDef := by
    intro y hy
    have h := (hc.2 y hy.1 hy.2).2.2.1
    have he : Matrix.of ((fun y : Space N => fun i j => matrixInProof_115 c y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
      rw [← matrixIdentity_235 c hy.2]
      rfl
    rw [he]
    exact h
  have evalEqNatDegree : ∀ (a : ℂ) (y : Space N), a ≠ 0 →
      (fun y : Space N => fun i j => matrixInProof_115 c y i j) (a • y) = (fun y : Space N => fun i j => matrixInProof_115 c y i j) y := by
    intro a y ha
    simp only [keyStarEq c ha y]
  obtain ⟨b, hb, hB⟩ := hLog N R (fun y => fun i j => matrixInProof_115 c y i j) K (contDiffOnGt c) evalEqNatDegree hK h0 hdInProof
  refine ⟨b, hb, fun X η z hX hη hPowEqDivMulCancel hValueEqZero_22 => ?_⟩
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

end Arithmetic.Hyperbolic.ToConeComplexOrderTheory
