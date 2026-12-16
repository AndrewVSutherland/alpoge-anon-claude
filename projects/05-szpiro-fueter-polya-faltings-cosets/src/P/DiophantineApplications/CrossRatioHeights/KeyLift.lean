import P.DiophantineApplications.CrossRatioHeights.EncardCondition

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvPolynomialIdentity_5 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem MvPolynomialIsHomogeneousAlgebraic_2.liftIdentity_8 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [MvPolynomialIsHomogeneousAlgebraic_2.lift, Pi.smul_apply, smul_eq_mul]
  exact mvPolynomialIdentity_5 (f.homogeneous e) a x

private theorem MvPolynomialIsHomogeneousAlgebraic_2.liftIdentity_21 (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.liftIdentity_8, ← pow_mul, pow_succ]

private theorem mulIdentity_1066 (b c : F) (u v : Fin 2 → F) :
    mLeLog (b • u) (c • v) = b * c * mLeLog u v := by
  simp only [mLeLog, Pi.smul_apply, smul_eq_mul]
  ring

theorem keyLift : LiftConditionCondition := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, mLeLog (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      mLeLog (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.liftIdentity_21, f.liftIdentity_21, mulIdentity_1066]
    simp [ha]
  simp only [MvPolynomialIsHomogeneousAlgebraic_2.LiftCondition_2, key, smul_ne_zero_iff_right ha]
end Arithmetic.PreperiodicPoints
