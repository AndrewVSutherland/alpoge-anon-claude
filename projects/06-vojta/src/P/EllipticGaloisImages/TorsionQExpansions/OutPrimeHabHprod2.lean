module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairFieldSimp2
public import P.EllipticGaloisImages.TorsionQExpansions.Corollaries2
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrime3
public import P.EllipticGaloisImages.TorsionQExpansions.HabHprod2
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrime4

@[expose] public section

namespace Corollaries.GenElimCondition

theorem outPrimeHabHprod (hS : SubringMulActionCondition) (hJImpl : CorollariesCondition) (hL : PeriodPairCondition) :
    PrimeZModCondition_13 ∧ PrimeZModCondition_2 ∧ PrimeZModCondition ∧ PrimeZModCondition_5 ∧ PrimeZModCondition_4 ∧
      PrimeZModCondition_3 ∧ PrimeZModCondition_7 :=
  ⟨corollariesInProof_71, powNeZeroFinCases, outPrime_2, outPrime_4, periodPairFieldSimp hL,
    habHprod hS hJImpl, outPrime_8⟩

end Corollaries.GenElimCondition
