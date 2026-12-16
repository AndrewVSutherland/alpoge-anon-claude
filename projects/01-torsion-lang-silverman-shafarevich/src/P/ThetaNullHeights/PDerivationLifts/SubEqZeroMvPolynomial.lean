module
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private noncomputable def mvPolynomialInProof_843 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma mvPolynomialEqCoeff_31 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_843 f R).coeff m = f (R.coeff m) := by
  classical
  rw [mvPolynomialInProof_843, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma evalIdentity_338 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (mvPolynomialInProof_843 f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [mvPolynomialInProof_843, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem subEqZeroMvPolynomial : InfiniteMvPolynomialCondition_6 := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : mvPolynomialInProof_843 f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [evalIdentity_338, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [mvPolynomialEqCoeff_31] using congrArg (fun R => R.coeff m) hf

end Arithmetic.AbelianHeights.PDerivationLifts
