module
public import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairFieldSimp
public import P.EllipticGaloisImages.TorsionQExpansions.Corollaries
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrime2
public import P.EllipticGaloisImages.TorsionQExpansions.HabHprod
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrime

@[expose] public section

namespace Corollaries

theorem outPrimeHabHprod (hS : SubringMulActionCondition) (hJImpl : CorollariesCondition) (hL : PeriodPairCondition) :
    PrimeZModCondition_13 ∧ PrimeZModCondition_2 ∧ PrimeZModCondition ∧ PrimeZModCondition_5 ∧ PrimeZModCondition_4 ∧
      PrimeZModCondition_3 ∧ PrimeZModCondition_7 :=
  ⟨corollariesInProof_71, powNeZeroFinCases, outPrime_2, outPrime_4, periodPairFieldSimp hL,
    habHprod hS hJImpl, outPrime_8⟩

end Corollaries
