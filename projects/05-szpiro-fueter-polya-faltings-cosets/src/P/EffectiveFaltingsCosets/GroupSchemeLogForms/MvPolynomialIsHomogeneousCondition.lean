import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage

namespace AbelianSetting

namespace SubgroupOfCondition

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def AevalCondition_5 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def AevalConditionAevalCondition_2 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  AevalCondition_5 ρ y ∧ ∀ p ∈ S, aeval y p = 0

def MvPolynomialIsHomogeneousCondition_28 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → aeval y q = 0

end SubgroupOfCondition

end AbelianSetting
