module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleGt_31 (w : PairMemDomUpperData L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q) (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    IsUniformLocal (pairVariables X fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) := by
  classical
  let s : expIdentity w.D q' → expIdentity w.D q := fun x => expIdentity_2 (w.linearIndependentMemSubmodule 1) q (-lieLeNorm (w.linearIndependentMemSubmodule 1) x)
  let e : expIdentity w.D q' × (κ → expIdentity w.D q) ≃ expIdentity w.D q' × (κ → expIdentity w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact ExportDependsOnTheory.submoduleIndep hU e

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
