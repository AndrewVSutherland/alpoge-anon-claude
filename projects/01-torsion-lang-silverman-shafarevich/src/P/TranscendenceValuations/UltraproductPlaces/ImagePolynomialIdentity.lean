import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def PlaceWithZeroCondition (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def placeWithZero (a : Finset Φ) : Set Φ := totalDegreeEqAeval fun x : a => (x : Φ)
def valuationEqOne_2 (v : PlaceImpl κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def imagePolynomialIdentity (v : PlaceImpl κ Φ) (a : Finset Φ) : Finset (MeasureSubgroupEquivCondition v) := a.image fun x => polynomialIdentity v (x * v.valuationIdentity_2 ^ valuationEqOne_2 v a)

end
end ValuationHeightToolkit
