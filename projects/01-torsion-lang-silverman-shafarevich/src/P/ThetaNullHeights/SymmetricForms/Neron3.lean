module
public import P.ThetaNullHeights.SymmetricForms.ConeAlgebraMap
public import P.ThetaNullHeights.SymmetricForms.DerivationCondition
public import P.ThetaNullHeights.SymmetricForms.BasisFinrank

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem neron_3 : ModelConditionCondition :=
  ModelConditionCondition.neron ModelConditionCondition.coneAlgebraMap ModelConditionCondition.derivationCondition_12 ModelConditionCondition.aevalCone

end Arithmetic.AbelianHeights.ThetaNullHeight
