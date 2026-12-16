module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial
namespace ArithmeticDeductionCondition_2

namespace PolynomialMvPolynomialCondition_21

theorem aevalAevalEqRed {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (R : BinaryPolynomialImpl) : φ (aevalAeval x y R) = aevalAeval (φ x) (φ y) R := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congrArg (fun f : BinaryPolynomialImpl →ₐ[ℚ] B => f R) h

theorem evalEqAevalAeval_2 (R : BinaryPolynomialImpl) (q : ℚ[X]) : R.eval q = aevalAeval X q R := by
  have h : ((aeval q : BinaryPolynomialImpl →ₐ[ℚ[X]] ℚ[X]).restrictScalars ℚ) = aevalAeval X q :=
    (aevalAevalEquiv ℚ ℚ[X]).symm.injective (by simp)
  simpa [aeval_def] using congrArg (fun f : BinaryPolynomialImpl →ₐ[ℚ] ℚ[X] => f R) h

theorem injectiveGt_24 (K : Type*) [Field K] [CharZero K] :
    Function.Injective fun n : ℕ => 1 / (n : K) := by
  intro m n h
  simpa using h

end PolynomialMvPolynomialCondition_21

open PolynomialMvPolynomialCondition_21 in
theorem aevalAevalEqZero_3 (R : BinaryPolynomialImpl) (η : PowerSeries ℂ) (h : aevalAeval PowerSeries.X η R = 0) (p : ℂ[X])
    (hp : (p : PowerSeries ℂ) = η) (s : ℂ) : aevalAeval s (p.eval s) R = 0 := by
  let c : ℂ[X] →ₐ[ℚ] PowerSeries ℂ := (coeToPowerSeries.algHom ℂ).restrictScalars ℚ
  have hc : ∀ f : ℂ[X], c f = (f : PowerSeries ℂ) := fun f => by simp [c]
  have hF : aevalAeval (X : ℂ[X]) p R = 0 := by
    apply coe_injective ℂ
    rw [← hc, aevalAevalEqRed, hc, hc, coe_X, hp, h]
    simp
  have := aevalAevalEqRed ((aeval s : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℚ) X p R
  rw [hF] at this
  simpa [aeval_def] using this.symm

open PolynomialMvPolynomialCondition_21 in
theorem evalIdentity_228 (R : BinaryPolynomialImpl) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (p : ℂ[X])
    (oneLeExpExp : ∀ s : ℂ, aevalAeval s (p.eval s) R = 0) :
    {n : ℕ | ∃ r : ℚ, p.eval (1 / (n : ℂ)) = r}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  choose! r hr using fun n (hn : n ∈ t) => ht hn
  let v : ℕ → ℚ := fun n => 1 / (n : ℚ)
  have hvImpl : Set.InjOn v t := (injectiveGt_24 ℚ).injOn
  set q : ℚ[X] := Lagrange.interpolate t v r
  have hqp : q.map (algebraMap ℚ ℂ) = p := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq t
      (v := fun n : ℕ => 1 / (n : ℂ)) (injectiveGt_24 ℂ).injOn ?_ ?_ ?_
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r hvImpl)
    · rw [hcard]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · intro n hn
      have h1 : (1 / (n : ℂ)) = algebraMap ℚ ℂ (v n) := by simp [v]
      rw [h1, eval_map, eval₂_at_apply, Lagrange.eval_interpolate_at_node r hvImpl hn, ← h1, hr n hn]
      simp
  apply hq q
  apply map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_zero]
  refine Polynomial.funext fun s => ?_
  rw [eval_zero, eval_map_algebraMap, evalEqAevalAeval_2]
  have := aevalAevalEqRed ((aeval s : ℚ[X] →ₐ[ℚ] ℂ)) X q R
  simp only [aeval_X] at this
  rw [this, ← eval_map_algebraMap, hqp, oneLeExpExp]

end ArithmeticDeductionCondition_2
end Arithmetic.Deduction.RationalValues
