module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ToAffinePoint

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

theorem rangeCondition_5 (hC : PrimeRangeCondition) : RangeCondition_9 := fun n d e ν hn he hν hc =>
  hprimInProof n d e ν fun p _ => hC p n d e ν hn he hν hc

end Arithmetic.Roth
