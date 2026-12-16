import P.EffectiveAbelianVarieties.BoxEnumeration.ExplicitConstantsForm
import P.EffectiveAbelianVarieties.BoxEnumeration.BlockSizeLamIdentity

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory AckCondition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def explicitConstantsForm_9 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  let S := towerConstFactorial (b + n) (factorialNatAbs T δ b) E
  let k := (factorialInProof_12 (b + n) S).factorial
  let H := factorialInProof_22 (b + n) (factorialNatAbs T δ b) S + 2 * denseInProof_2 b k ^ 2
  explicitConstantsForm T δ b k H (blockSizeLamIdentity T H)

def explicitConstantsForm_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  explicitConstantsForm_9 T (factorialRange e C (b + n)) δ b

def NumberFieldBasisCondition_11 : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ (K : snocLast) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      (∀ x ∈ explicitConstantsForm_4 T e C δ b, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A) ∧
        ∀ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ explicitConstantsForm_4 T e C δ b, XIdentityGetCondition (x.subInProof_8 β) A

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
