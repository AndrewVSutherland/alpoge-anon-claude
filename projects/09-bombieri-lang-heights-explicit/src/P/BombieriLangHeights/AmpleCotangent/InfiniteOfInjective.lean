import P.BombieriLangHeights.AmpleCotangent.NumberFieldLogHeightCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

namespace CharZeroMvPolynomialCondition_36

variable {F τ : Type} [Field F]

theorem evalEqValue {Λ : Set τ} (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (aevalInProof_2 s z y b a) = s.valueImpl a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold aevalInProof_2 MvPolynomialPosHomogeneousTrueData.valueImpl
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem algebraMapGt_2 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, EqnCondition ρ z (y j)) (t : Fin q → F) : EqnCondition ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end CharZeroMvPolynomialCondition_36

open CharZeroMvPolynomialCondition_36 in
theorem infiniteOfInjective_2 : CharZeroMvPolynomialCondition_36 := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, evalEqValue]
  exact hs.glue _ (algebraMapGt_2 ρ z y hy t) a b b'

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
