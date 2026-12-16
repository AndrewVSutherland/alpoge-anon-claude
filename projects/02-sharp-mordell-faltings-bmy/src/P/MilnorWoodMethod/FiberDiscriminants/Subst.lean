import P.MilnorWoodMethod.FiberDiscriminants.ExpBound

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

def arithmeticInProof_171 (u : ComputableIrreducibleCondition k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : CardZModCondition k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem evalRingHomIdentity_3 (u : ComputableIrreducibleCondition k d) (T : ℂ) : (arithmeticInProof_171 u).map (evalRingHom T) = u.F T := by
  simp only [arithmeticInProof_171, ComputableIrreducibleCondition.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem sumIdentity_817 (u : ComputableIrreducibleCondition k d) : arithmeticInProof_171 u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : CardZModCondition k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [arithmeticInProof_171, sub_eq_add_neg, add_assoc]

private theorem degreeLtK (hk : 0 < k) (u : ComputableIrreducibleCondition k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : CardZModCondition k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem monicInProof_15 (hk : 0 < k) (u : ComputableIrreducibleCondition k d) : (arithmeticInProof_171 u).Monic := by
  rw [sumIdentity_817]
  exact monic_X_pow_add (degreeLtK hk u)

theorem natDegreeEqK_2 (hk : 0 < k) (u : ComputableIrreducibleCondition k d) : (arithmeticInProof_171 u).natDegree = k := by
  rw [sumIdentity_817, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degreeLtK hk u

theorem monicEqK (hk : 0 < k) (u : ComputableIrreducibleCondition k d) (T : ℂ) : (u.F T).Monic := by
  rw [← evalRingHomIdentity_3]
  exact (monicInProof_15 hk u).map _

theorem natDegreeEqK (hk : 0 < k) (u : ComputableIrreducibleCondition k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← evalRingHomIdentity_3, (monicInProof_15 hk u).natDegree_map, natDegreeEqK_2 hk]

theorem mapAddMapSubEq (u : ComputableIrreducibleCondition k d) (φ f : A) : subst φ f (arithmeticInProof_171 u) = existsMvPolynomialAeval_2 u.1 φ f := by
  simp only [subst, arithmeticInProof_171, existsMvPolynomialAeval_2, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem evalRingHomIdentity_5 (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => aevalEqEval_5 x φ q

theorem iffMonicMapMul (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (hu : existsMvPolynomialAeval_2 u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ arithmeticInProof_171 u ∣ P := by
  have hm := monicInProof_15 hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, mapAddMapSubEq, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ arithmeticInProof_171 u with hr
  have hdegImpl : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := natDegreeEqK_2 hk u
      rw [e, natDegree_one] at this
      omega
    rwa [natDegreeEqK_2 hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (arithmeticInProof_171 u), map_add, map_mul, mapAddMapSubEq, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ hdegImpl, Finset.sum_range] at h0
  have h1 := (addGtPow_2 hf).aEqZero (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, polynomialIdentity_6,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end Arithmetic.MilnorWood.PointedCurveAlgebra
