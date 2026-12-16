module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.EvalIdentityEqRes
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.EvalIdentityEqRed
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.RedBound
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.EvalIdentityIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))

theorem subgroupEquivEqRes (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* AlgebraicClosureZMod P) :
    (∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ),
      evalIdentity_4.resSub ω ι ((evalIdentity_4.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (evalIdentity_4.resSub ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : evalIdentity_4.W.M.Sub κ)
      (S' : evalIdentity_4.W.M.Sub κ'), evalIdentity_4.resSub ω ι (S.directSum S') = (evalIdentity_4.resSub ω ι S).directSum (evalIdentity_4.resSub ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : evalIdentity_4.W.M.Sub κ), (evalIdentity_4.resSub ω ι S).map (t.map ι) ≤ evalIdentity_4.resSub ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, evalIdentity_4.resSub ω ι (evalIdentity_4.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact evalIdentity_4.evalIdentityEqRes ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact evalIdentity_4.evalIdentityIdentity_23 ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact evalIdentity_4.redBound_2 ω ι hb t S
  · intro U
    exact evalIdentity_4.evalIdentityEqRed ω ι U

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
