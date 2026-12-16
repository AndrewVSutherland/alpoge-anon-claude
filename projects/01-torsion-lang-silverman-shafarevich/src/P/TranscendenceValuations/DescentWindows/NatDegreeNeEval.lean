import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv
set_option autoImplicit false

namespace EffectiveElimination.C.SumAlgEquivSumAssocTheory
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

theorem natDegreeNeEval_2 : MonoSubringValuationSubringData where
  mono h := fun ⟨R, b, e⟩ => ⟨R, boundedDegree_14 h b, e⟩
  var t := ⟨X (.inl t), boundedDegreeMvPolynomial_9 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), boundedDegreeMvPolynomial_9 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, boundedDegreeMvPolynomial_10, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', boundedDegree_23 b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', boundedDegree_19 b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, boundedDegree_20 b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (boundedDegreeCard_2 b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, boundedDegreeCard_4 b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, boundedDegree_14 (le_of_eq (by ring)) (boundedDegreeAeval (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [boundedDegree_14 (Nat.le_succ _) (d t), boundedDegree_14 (Nat.le_add_left _ _) (boundedDegreeMvPolynomial_9 _)]
    · simp only [e, f]
      exact bindEqAeval c Q R
  vEqZero := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      boundedDegree_14 ?_ (boundedDegreeCard_2 (g := 1 + (N + 1) * e) fun μ => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (boundedDegreeCard_2 (g := e) fun i : Fin (N + 1) => boundedDegree_14 (by have := (μ i).2; omega)
          (boundedDegree_20 (boundedDegreeMvPolynomial_9 (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact boundedDegreeMvPolynomial_7
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, ProjectiveDynamics.aevalEqZero]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end EffectiveElimination.C.SumAlgEquivSumAssocTheory
