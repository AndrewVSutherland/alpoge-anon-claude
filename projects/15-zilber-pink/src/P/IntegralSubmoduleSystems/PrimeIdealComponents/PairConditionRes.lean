module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.NonemptyOfIsPushforward
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.HuHcard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem isPrimeInProof_2 (p : valuationSubringInProof L) : p.1.isPrimeIffEval.IsPrime := RingHom.ker_isPrime p.1.ι

def finiteDimensionalAlgebraicNumbers {P : Nat.Primes} (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.PrimesIdealIsPrimeExtData P 𝔓 :=
  (PrimesIdealIsPrimeExtData.nonempty_of_isPushforward h hP 𝔓 hIdealMembership).some

def haveIIsPrime (p : valuationSubringInProof L) : h.PrimesIdealIsPrimeExtData p.1.P p.1.isPrimeIffEval :=
  haveI := isPrimeInProof_2 p
  h.finiteDimensionalAlgebraicNumbers p.2 p.1.isPrimeIffEval (ringHomMembership p.1.ι)

def pairCondition (p : valuationSubringInProof L) : PairCondition L (𝓞 L) h.W.M p.1.P p.1.isPrimeIffEval :=
  h.coneInProof_2 p (h.haveIIsPrime p).logIdeal_4 (h.haveIIsPrime p).ε (h.haveIIsPrime p).hε (h.haveIIsPrime p).hSubMemPow (h.haveIIsPrime p).hε0 (h.haveIIsPrime p).hu
    (h.haveIIsPrime p).hu' (h.haveIIsPrime p).hcard

def pairConditionRes (p : valuationSubringInProof L) : DepSubalgebraEndDegreeDepData (h.pairCondition p) p.1.ι (h.A.res p.1.P).M :=
  h.huHcard p (h.haveIIsPrime p).logIdeal_4 (h.haveIIsPrime p).ε (h.haveIIsPrime p).hε (h.haveIIsPrime p).hSubMemPow (h.haveIIsPrime p).hε0 (h.haveIIsPrime p).hu
    (h.haveIIsPrime p).hu' (h.haveIIsPrime p).hcard

end Ext

end ZeroFreeHalfPlane.Field
