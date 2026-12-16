module
public import P.SzpiroConjecture.DiophantineCorollaries.XDen
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement AlgebraMapCondition_6

def CorollariesCondition_679 : Prop := CastRingHomSeparableCondition_13 → PrimeConditionIsOfFinAddOrder → PrimeConditionIsOfFinAddOrder_10

def DenConditionCondition_3 : Prop := DenCondition → CastRingHomSeparableCondition_13 → HeightLogHeightCondition_7

end Corollaries
