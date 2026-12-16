import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableInt

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory

def NumberFieldBasisCondition_15 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : snocLast) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      ∀ x ∈ explicitConstantsForm_4 T e C δ b, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A

theorem tableInt_3 : NumberFieldBasisCondition_15 := fun _ _ _ _ _ _ _ table _ b δ₀ int => (encodableEncodeBoundedDegree table δ₀ int _ b).1

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
