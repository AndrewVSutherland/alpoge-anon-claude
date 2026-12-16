import P.EffectiveAbelianVarieties.BoxEnumeration.NumberFieldBasisCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableInt2
import P.EffectiveAbelianVarieties.BoxEnumeration.TrueGt

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory AckCondition

theorem encodableEncodeBoundedDegree {n : ℕ} {K : snocLast} [NumberField K] {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodableEncode β δ)) (E b : ℕ) :
    (∀ x ∈ explicitConstantsForm_9 T E δ b, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A) ∧
      (BoundedDegreeImpl (b + n) (factorialNatAbs T δ b) (towerConstFactorial (b + n) (factorialNatAbs T δ b) E) →
        ∀ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ explicitConstantsForm_9 T E δ b, XIdentityGetCondition (x.subInProof_8 β) A) := by
  unfold explicitConstantsForm_9
  generalize towerConstFactorial (b + n) (factorialNatAbs T δ b) E = S
  exact (isAdmissibleEncodableEncode_2 table δ₀ int (Nat.factorial_ne_zero _) (factorialDivisibility_3 _ S) (notGeLeOfDvdMem table)
    (fun p _ ι l => (encodableEncodeIdentity table δ₀ int p ι l).2) b (trueGt_2 table _)).imp
      (outEncodableEncode int (factorialDivisibility_3 _ S)) fun q bound => existsOut table δ₀ int bound rfl rfl q

theorem tableInt : NumberFieldBasisCondition_11 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (encodableEncodeBoundedDegree table δ₀ int _ b).imp_right fun q => q (addSubgroupInProof_18 e C h _ _ _ le_rfl)

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
