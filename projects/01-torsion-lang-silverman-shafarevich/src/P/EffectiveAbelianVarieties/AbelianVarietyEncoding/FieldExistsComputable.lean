import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.ComputableDistinct
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.PowGt
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Factorial
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Equations
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.ToGrpAndCongrRight

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

variable [Primcodable AlgebraicNumbers]

theorem ComputableMatrixCondition_2.valuationComputable (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} (h : ComputableMatrixCondition_2 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → AlgebraicNumbersNumberFieldCondition R b := by
  have covers := elimCondition_3 algebraMapAlgebraicNumbers (h.linearUnit_2 hβ)
  obtain ⟨q, H, hq, hH, q₀, valuationBound_2⟩ := computableDistinct hβ algebraMapAlgebraicNumbers linearUnit covers
    (computableFactorial_5 hβ (h.factorialInProof_45 hβ)) lowInfinitePlace numberFieldDiscrDivisibility keyIntermediateField
  obtain ⟨B, hB, small⟩ := existsComputable_3 hβ (computableFunProp hβ h)
  exact existsComputable_2 field (D := fun n q => 4 ^ B n (q * q))
    (ComputableAlgebraicNumbers.affineHeightIdeal.pow (.const 4) (hB.comp .fst (ComputableAlgebraicNumbers.affineHeightIdeal.mul .snd .snd))) hH hq q₀ covers valuationBoundLink small.powGt_9 valuationBound_2

theorem existsComputable_9 (field : ComputableAlgebraicNumbersCondition) (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) :
    ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition R b :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  ((bGt_2 h level b).valuationComputable field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem fieldExistsComputable_2 : PrimcodableAlgebraicCondition_3 := fun field => ⟨fun h => existsComputable_9 field (.inl h), fun h =>
  ((levelComputable h).valuationComputable field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end ExplicitAbelianVarieties

theorem AbelianVarietyEnumeration.fieldExistsComputable_2 : AbelianVarietyEnumeration.PrimcodableAlgebraicCondition_3 :=
  AbelianVarietyEnumeration.impInProof_18 ExplicitAbelianVarieties.fieldExistsComputable_2
