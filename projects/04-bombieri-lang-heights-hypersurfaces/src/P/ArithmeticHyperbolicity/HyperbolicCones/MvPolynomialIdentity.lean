import P.ArithmeticHyperbolicity.HyperbolicCones.Cone

noncomputable section

open Filter Topology

namespace Arithmetic.Hyperbolic.EvalContinuousLinearMapHasStrictTheory

variable {N : ℕ}

private theorem hasStrictFDerivAtGtMvPolynomial (p : MvPolynomial (Fin N) ℂ) (y : Space N) :
    HasStrictFDerivAt (fun z : Space N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : Space N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : Space N => z i) (ContinuousLinearMap.proj i : Space N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : Space N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem evalGt_7 (p : MvPolynomial (Fin N) ℂ) (y : Space N) :
    ∃ L : Space N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : Space N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = evalLeUniv p y ⬝ᵥ v := by
  refine ⟨_, hasStrictFDerivAtGtMvPolynomial p y, fun v => ?_⟩
  simp [evalLeUniv, dotProduct]

theorem analyticAtGtMvPolynomial (p : MvPolynomial (Fin N) ℂ) (y : Space N) :
    AnalyticAt ℂ (fun z : Space N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space N)) p y (Set.mem_univ y)

theorem mvPolynomialIdentity_13 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : Space N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdegImpl := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← hdegImpl]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem powIdentity_176 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : Space N) :
    evalLeUniv p (c • y) = c ^ (d - 1) • evalLeUniv p y := by
  funext i
  simp only [evalLeUniv, Pi.smul_apply, smul_eq_mul]
  exact mvPolynomialIdentity_13 hp.pderiv c y

theorem mvPolynomialIdentity_82 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : Space N) :
    evalLeUniv p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [evalLeUniv, dotProduct, mul_comm]

end Arithmetic.Hyperbolic.EvalContinuousLinearMapHasStrictTheory
