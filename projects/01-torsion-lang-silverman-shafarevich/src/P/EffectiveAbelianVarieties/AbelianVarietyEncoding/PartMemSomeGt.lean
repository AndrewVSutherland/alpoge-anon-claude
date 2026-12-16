import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety3
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableInt

namespace AbelianVarietyEncoding

open ExplicitAbelianVarieties.AbelianVarietyEnumeration

theorem partMemSomeGt {e C} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) : GroundBasisCondition fun T δ b => .some (explicitConstantsForm_4 T e C δ b) :=
  tableOfBasis fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, tableInt e C h K n β T t δ b o i⟩

end AbelianVarietyEncoding
