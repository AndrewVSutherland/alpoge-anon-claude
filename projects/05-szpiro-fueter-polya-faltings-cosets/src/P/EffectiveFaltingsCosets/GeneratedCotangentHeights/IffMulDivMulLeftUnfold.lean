module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem iffMulDivMulLeftUnfold {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.ArithmeticActionCondition (c • z) ↔ ω.ArithmeticActionCondition z := by
  have hNeInProof : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have infinitePlaceInProof_41 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold MvPolynomialHomogeneousIsData_2.ArithmeticActionCondition
  simp_rw [hNeInProof, infinitePlaceInProof_41]

end Corollaries.GeneratedCotangent
