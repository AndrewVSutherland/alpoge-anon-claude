import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ContDiffOnPiStarNeZeroTheory

open ConjTransposeContDiffTheory

variable {N R : ℕ}

private theorem normIdentity_3 (a : ℂ) (y : Space N) : detIdentity (a • y) = ‖a‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem keyStarEq (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space N) :
    matrixInProof_115 c (a • y) = matrixInProof_115 c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (detIdentity (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (detIdentity y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', normIdentity_3]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [matrixInProof_115, Matrix.of_apply, key]

theorem matrixIdentity_235 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space N} (hy : detIdentity y = 1) :
    matrixInProof_115 c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [matrixInProof_115, hy]

theorem contDiffOnGt (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : Space N => fun i j => matrixInProof_115 c y i j) {0}ᶜ := by
  have hptImpl : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : Space N => y p.1 * star (y p.2) / (detIdentity y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : Space N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : Space N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (detIdentity : Space N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : Space N => (detIdentity y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (arithmeticPos_2 hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : Space N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (detIdentity y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (hptImpl p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => logHeightLeFinrank (c i j)

end Arithmetic.Hyperbolic.ContDiffOnPiStarNeZeroTheory
