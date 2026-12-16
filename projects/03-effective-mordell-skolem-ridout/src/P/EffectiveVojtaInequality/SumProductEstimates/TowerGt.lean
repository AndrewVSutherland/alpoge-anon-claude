import P.VojtaSharpForm.GermDepthBounds.AdjoinRange
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveVojtaInequality.VojtaBoundAssembly.SizesFrames
import P.EffectiveVojtaInequality.SumProductEstimates.BoundedDegreeMvPolynomial

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Arithmetic.V.EffectiveForm AbcStatement

theorem towerGt_3 : NumberFieldFinrankCondition_195 fun g => tower 5 (10 ^ 8 * (g + 1) ^ 3) :=
  boundedDegreeMvPolynomial_36 boundedDegree_2 _ (Corollaries.LaplacianWNonnegTheory.sizesFrames boundedDegree_2 _ Arithmetic.V.SharpForm.towerCondition.1)

end Corollaries.SumProduct.ExplicitConstantsForm
