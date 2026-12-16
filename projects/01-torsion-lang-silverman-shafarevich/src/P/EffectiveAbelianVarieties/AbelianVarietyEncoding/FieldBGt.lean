import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.ExpKerCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.LowInfinitePlace
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.GroundAbelianVariety
import P.EffectiveAbelianVarieties.CoordinateChartHeights.IffLinearIndependentSubmodule
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.KeyIntermediateField
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.GetDIdentity
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition2

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem ComputableMatrixCondition_2.framesLinearLinearUnit {β : ℕ → ℕ} (h : ComputableMatrixCondition_2 β) (hβ : Computable β) :
    ComputableNumberFieldCondition_7 β :=
  framesLinear hβ algebraMapAlgebraicNumbers linearUnit (elimCondition_3 algebraMapAlgebraicNumbers (h.linearUnit_2 hβ))
    (computableFactorial_5 hβ (h.factorialInProof_45 hβ)) lowInfinitePlace numberFieldDiscrDivisibility keyIntermediateField

theorem bGt_7 [Primcodable AlgebraicNumbers] (field : ComputableAlgebraicNumbersCondition) (search : PrimcodableAlgebraicNumbersCondition_2)
    (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) : AlgebraicNumbersComputableCondition fun _ => b :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  groundAbelianVariety field (.const b) (infinitePlaceTable lowInfinitePlace)
    ((bGt_2 h level b).framesLinearLinearUnit (.const b)) search

theorem fieldBGt (search : PrimcodableAlgebraicNumbersCondition_2) : PrimcodableAlgebraicNumbersCondition :=
  ⟨existsPrimcodableAlgebraicNumbers, fun field => ⟨fun h => bGt_7 field search (.inl h), fun h =>
    groundAbelianVariety field .id (infinitePlaceTable lowInfinitePlace) ((levelComputable h).framesLinearLinearUnit .id) search⟩⟩

end ExplicitAbelianVarieties
