module
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

private theorem mvPolynomialIdentity_5 {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem liftCondition_179 : LiftCondition_231 := by
  intro F _ δ f a x
  funext e
  simp only [MvPolynomialIsHomogeneousAlgebraic_2.lift, Pi.smul_apply, smul_eq_mul]
  exact mvPolynomialIdentity_5 (f.homogeneous e) a x

end Arithmetic.PreperiodicPoints
