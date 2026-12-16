module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

def CorollariesCondition_422 : Prop :=
  TendstoNaiveHeightCondition → NaiveHeightLogMaxCondition → IsOfFinAddOrderCondition → PrimeConditionLogMaxCondition → PrimeConditionIsOfFinAddOrder

theorem corollariesInProof_281 (hL : TendstoNaiveHeightCondition) (h : CorollariesCondition_422) :
    CorollariesCondition_111 :=
  fun hC hZImpl cardCondition_62 ↦ h hL hC hZImpl cardCondition_62

end Corollaries
