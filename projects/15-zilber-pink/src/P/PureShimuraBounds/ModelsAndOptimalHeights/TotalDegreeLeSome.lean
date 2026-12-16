import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.GeneralPosition.MvPolynomialEqEval

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory
open PureShimura MvPolynomial
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (subalgebraInProof_6)

theorem aevalEqPolynomial_2 {σ : Type} [Fintype σ] (b : σ → ℂ) {P Q : MvPolynomial σ ℂ} (h : ∀ x, eval x Q = eval (fun i => b i * x i) P) (ν : σ →₀ ℕ) :
    Q.coeff ν = (∏ i, b i ^ ν i) * P.coeff ν := by
  classical
  have e : Q = ∑ d ∈ P.support, monomial d ((∏ i, b i ^ d i) * P.coeff d) := MvPolynomial.funext fun x => by
    rw [h, eval_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with m
  · rfl
  · rw [notMem_support_iff.1 m, mul_zero]

section
variable {μ R : Type} [Fintype μ] [CommRing R] {N : ℕ}
def pp (v : Fin N → μ → R) : MvPolynomial (Option μ) R := ∏ q, (X none - ∑ a, C (v q a) * X (some a))
theorem evalEqSum_21 (v : Fin N → μ → R) (g : R →+* ℂ) (x : Option μ → ℂ) :
    eval₂ g x (pp v) = ∏ q, (x none - ∑ a, g (v q a) * x (some a)) := by
  simp only [pp, ← coe_eval₂Hom, map_prod, map_sub, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C]
theorem sumLeN_2 (v : Fin N → μ → R) {ν : Option μ →₀ ℕ} (h : ν ∈ (pp v).support) : ∑ o, ν o ≤ N := by
  have e : (pp v).IsHomogeneous (∑ _q : Fin N, 1) := IsHomogeneous.prod _ _ _ fun q _ =>
    (isHomogeneous_X R none).sub (IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_C_mul_X _ _)
  have := (le_totalDegree h).trans e.totalDegree_le
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  simpa using this
theorem bbImpl (s : ℂ) (ν : Option μ →₀ ℕ) : ∏ o : Option μ, (o.elim 1 fun _ => s) ^ ν o = s ^ ∑ a, ν (some a) := by
  rw [Fintype.prod_option, ← Finset.prod_pow_eq_pow_sum]
  simp
end

theorem sym : SubmoduleMvPolynomialCondition_2 := fun D M k κ μ _ θ j N u wt sh => by
  let U : Fin N → μ → subalgebraInProof_6 D := fun q a => ⟨fun y => u y q a, sh.1 q a⟩
  let g : MatrixMvPolynomialCondition D.n ℝ → subalgebraInProof_6 D →+* ℂ := fun y => (Pi.evalRingHom _ y).comp (subalgebraInProof_6 D).val.toRingHom
  have isHomogeneousIdentity : ∀ ν : Option μ →₀ ℕ, D.subringInProof_4 M (k * (j * ∑ a, ν (some a))) ((pp U).coeff ν).1 := fun ν => ⟨((pp U).coeff ν).2, fun γ hγ y hy => by
    obtain ⟨e, he⟩ := sh.2 γ hγ
    have := aevalEqPolynomial_2 (fun o : Option μ => o.elim 1 fun _ => D.castGt (adjoinEqA D γ) y ^ (k * j)) (P := map (g y) (pp U)) (Q := map (g (arithmeticAction γ y)) (pp U))
      (fun x => by
        rw [eval_map, eval_map, evalEqSum_21, evalEqSum_21]
        refine Eq.trans ?_ (Equiv.prod_comp e _)
        refine Finset.prod_congr rfl fun q _ => congrArg₂ (· - ·) (one_mul _).symm (Finset.sum_congr rfl fun a _ => ?_)
        have := congrFun (he q y hy) a
        change u (arithmeticAction γ y) q a * x (some a) = u y (e q) a * (D.castGt (adjoinEqA D γ) y ^ (k * j) * x (some a))
        rw [this, Pi.smul_apply, smul_eq_mul]
        ring) ν
    rw [coeff_map, coeff_map, bbImpl, ← pow_mul, mul_assoc k] at this
    exact this⟩
  choose P p1 p2 using fun ν => (wt.2 _ _).1 (isHomogeneousIdentity ν)
  refine ⟨∑ ν ∈ (pp U).support, rename Sum.inl (P ν) * ∏ o, X (Sum.inr o) ^ ν o, totalDegree_finsetSum_le fun ν hν => ?_,
    fun y hy s _ t₀ t => ?_⟩
  · have l := sumLeN_2 U hν
    refine (((p1 ν).rename_isHomogeneous (f := Sum.inl)).mul
      (IsHomogeneous.prod Finset.univ _ (fun o => ν o) fun o _ => isHomogeneous_X_pow (Sum.inr o) (ν o))).totalDegree_le.trans ?_
    have l' : ∑ a, ν (some a) ≤ N := by rw [Fintype.sum_option] at l; omega
    rw [mul_add, mul_one, mul_comm N]
    exact add_le_add (Nat.mul_le_mul_left j l') l
  · have e := evalEqSum_21 U (g y) fun o => (o.elim 1 fun _ => s ^ j) * o.elim t₀ t
    rw [eval₂_eq'] at e
    refine Eq.trans ?_ (e.trans (Finset.prod_congr rfl fun q _ => congrArg₂ (· - ·) (one_mul _) (Finset.sum_congr rfl fun a _ => ?_)))
    · rw [ev, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul, eval_rename, Sum.elim_comp_inl, RelAevalAllRelData.mvPolynomialIdentity_2 (p1 ν), ← p2 ν y hy, map_prod]
      simp only [map_pow, eval_X, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, bbImpl, pow_mul]
      change _ = ((pp U).coeff ν).1 y * _
      ring
    · change u y q a * (s ^ j * t a) = t a * (s ^ j * u y q a)
      ring

end PureShimuraBounds.SepSmulRightInjectiveTheory.InvInvZpowNegOneTheory
