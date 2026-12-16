module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MapZeroNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem posGt_4 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    QuantitativeCondition w.toSubmoduleMaskElimMaskData (normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (X (pos α))) s) := by
  classical
  let r : (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) →+ (∀ α : κ, expIdentity w.D (AlgebraicNumbersImpl (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : expIdentity w.D (AlgebraicNumbersImpl (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : IsUniformLocal fun o (α : κ) => X (pos α) o := hX.comp (cardEqFintypeCardCardSubtype r hr)
  have hI : MutuallyIndependent fun α => X (pos α) := (iffCardSubmoduleIndep.mp hU).2
  have hC : MutuallyIndependent fun α => submoduleInProof_48 p (X (pos α)) :=
    locLocGt hI (fun _ x => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) x))
  exact locUnfold (h := w.toSubmoduleMaskElimMaskData) _ hC s

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MapZeroNeZeroTheory
