import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition

namespace ExplicitAbelianVarieties

open Matrix

def MatrixDetCondition_19 {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ThetaCharacteristics.K.subringMvPolynomial Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧
    (∀ z ∈ addSubgroupInProof_3 Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ NumberFieldExpCondition_3 H Ω ∧ FoldrExpCondition R Ω

def ComputableCondition_105 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, IntermediateFieldAlgebraicClosure_2 n (MatrixDetCondition_19 (H n) (R n))

def ComputableConditionCondition_17 : Prop := IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ComputableCondition_105 ∧ ComputableAddSubgroupCondition_3

end ExplicitAbelianVarieties
