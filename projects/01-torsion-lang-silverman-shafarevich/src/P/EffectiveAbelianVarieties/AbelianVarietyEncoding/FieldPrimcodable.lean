import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.SubalgebraMatrixField
import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.SearchProcedure
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldBGt
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem XIdentityGetCondition.isomorphicInProof_2 {K : snocLast} {x : AlgebraicNumbersCarrier} {A B : OverSpecGrpGaloisData K} (h : XIdentityGetCondition x A) (k : XIdentityGetCondition x B) :
    IsomorphicImpl A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact isomorphicInProof c c' (fun y => (h y).trans (k y).symm) z z'

theorem fieldInProof_9 : PrimcodableAlgebraicNumbersCondition_2 := subalgebraMatrixComputable_2 subalgebraMatrixField

theorem fieldBGt_2 : PrimcodableAlgebraicNumbersCondition := fieldBGt fieldInProof_9

theorem bGt_11 [Primcodable AlgebraicNumbers] (field : ComputableAlgebraicNumbersCondition) (h : Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) :
    AlgebraicNumbersComputableCondition fun _ => b := bGt_7 field fieldInProof_9 (.inr h) b

end ExplicitAbelianVarieties
