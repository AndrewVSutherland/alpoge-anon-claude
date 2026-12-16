import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open Matrix NumberField GaloisIsCommMonObjOfIsProperOfTheory

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def matrixInProof_410 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => matrixInProof_84 Ω).submatrix finProdFinEquiv.symm id

def IsFormImpl (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := ThetaCharacteristics.K.subringMvPolynomial W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ addSubgroupInProof_3 W ↔ ∃ m : κ → ℤ, N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

def ComputableMatrixCondition_10 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ n M, M ≠ 0 → 8 ∣ M → IntermediateFieldAlgebraicClosure_2 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixAddSubgroupCondition Λ Ω ∧ ∀ W, IsFormImpl (matrixInProof_410 Ω) W →
    ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (8 * g * 4) M L), z.Ω = W ∧ Module.finrank ℚ L ≤ D (n + M) ∧
      Real.log |(discr L : ℝ)| ≤ D (n + M)

end ExplicitAbelianVarieties
