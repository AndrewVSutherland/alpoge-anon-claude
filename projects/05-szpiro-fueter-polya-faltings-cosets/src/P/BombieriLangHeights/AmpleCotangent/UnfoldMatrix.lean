import P.BombieriLangHeights.AmpleCotangent.NumberFieldLogHeightCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open Height

namespace NumberFieldLogHeightCondition_16

theorem matrixIdentity_830 {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    matrixInProof_80 Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold matrixInProof_80
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end NumberFieldLogHeightCondition_16

theorem unfoldMatrix_4 : NumberFieldLogHeightCondition_16 := by
  intro F τ _ _ _ Λ z y
  unfold logHeightMatrix
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => matrixInProof_80 Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (NumberFieldLogHeightCondition_16.matrixIdentity_830 Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
