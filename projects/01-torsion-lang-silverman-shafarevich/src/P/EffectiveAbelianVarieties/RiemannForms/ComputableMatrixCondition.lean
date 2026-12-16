import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open Matrix

def finProdFinEquivEquiv (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixInProof_220 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (finProdFinEquivEquiv h) (finProdFinEquivEquiv h)

def ComputableMatrixCondition_8 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IntermediateFieldAlgebraicClosure_2 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixAddSubgroupCondition Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    IntermediateFieldAlgebraicClosure_2 (H n) P → ∃ Λ', P Λ' ∧ AddSubgroupCondition_2 Λ' (addSubgroupInProof_3 (matrixInProof_220 Ω))

end ExplicitAbelianVarieties
