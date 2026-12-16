import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam

namespace Arithmetic.D
open Polynomial

noncomputable def subringInProof_262 : (subringInProof_4 ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def DataSubringCondition : Prop := DataImpl 3 2 subringInProof_262 1 0 0

end Arithmetic.D
