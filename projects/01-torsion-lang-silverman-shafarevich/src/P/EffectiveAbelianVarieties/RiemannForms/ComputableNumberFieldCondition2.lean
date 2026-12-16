import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition2

namespace ExplicitAbelianVarieties

open Matrix

variable {g h : ℕ}

def MatrixCondition_14 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixInProof_84 Ω = matrixInProof_84 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def ComputableAddSubgroupCondition_5 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → MatrixAddSubgroupCondition Λ W → BijectiveCondition (matrixInProof_84 W) j →
  SubringMatrixAddSubgroupCondition j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ThetaCharacteristics.K.subringMvPolynomial Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ (∀ z ∈ addSubgroupInProof_3 Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      MatrixCondition_14 Ω W (H t).factorial

def ComputableNumberFieldCondition_8 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : GaloisIsCommMonObjOfIsProperOfTheory.snocLast) [NumberField L]
  (z : MatrixRootIntermediateFieldData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → ThetaCharacteristics.K.subringMvPolynomial W →
  NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → NumberFieldExpCondition_3 (H n) z.Ω

end ExplicitAbelianVarieties
