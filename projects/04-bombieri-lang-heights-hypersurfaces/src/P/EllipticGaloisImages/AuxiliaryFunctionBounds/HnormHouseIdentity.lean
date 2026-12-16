module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PrimeFactors

@[expose] public section

namespace Corollaries

theorem hnormHouseIdentity : NumberFieldPrimeCondition_2 := by
  intro K _ _ S S₀ hS hCardIdentity_4 hsum
  obtain ⟨_, _, _, l, hl, hLogBound_44, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    houseIdentity_8 (K := K) hS hCardIdentity_4 hsum
  exact ⟨l, hl, hLogBound_44, hlb, q, hq, hlq, hnorm⟩

end Corollaries
