import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.AnalyticAtIffEventuallyTheory

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def matrixDependent (P : ι → MvPolynomial (Fin N) ℂ) (y : Space N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem continuousGtEval_3 (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : Space N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem continuousMatrixDependent (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (matrixDependent P) :=
  continuous_pi fun m => continuous_pi fun i => continuousGtEval_3 (pderiv i (P m))

theorem hasDerivAtGtMvPolynomial_2 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space N} {V : Space N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (evalLeUniv p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : evalLeUniv (C a) (X t) ⬝ᵥ V = 0 := by
      unfold evalLeUniv
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [evalLeUniv, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [evalLeUniv, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem hasDerivAtGtEval_3 (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space N} {V : Space N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (matrixDependent P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => hasDerivAtGtMvPolynomial_2 (P m) h

theorem analyticAtGtEval_3 (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => hasDerivAtGtEval_3 (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.AnalyticAtIffEventuallyTheory
