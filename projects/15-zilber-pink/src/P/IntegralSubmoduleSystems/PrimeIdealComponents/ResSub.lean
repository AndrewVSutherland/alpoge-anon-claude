module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.OverSpecEqAct

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def resSub {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (matrixInProof_108 h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem resSubIdentity (hP : ValuationCondition L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.resSub ι (S.directSum S') = (h.resSub ι S).directSum (h.resSub ι S') :=
  h.polynomialIdentityIdentity_3 P hP ι S S'

theorem resSubBound_3 (hP : ValuationCondition L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.resSub ι S).map (t.map ι) ≤ h.resSub ι (S.map (toF t)) :=
  h.polynomialIdentityBound P hP ι t S

end Ext

end ZeroFreeHalfPlane.Field
