module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4

theorem posGt {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, MixedSampleSpace → expIdentity D (AlgebraicNumbersImpl γ)) (h : IsUniformLocal (fun o γ => X γ o)) : IsUniformLocal (fun o α => X (pos α) o) := by
  let f : (∀ γ, expIdentity D (AlgebraicNumbersImpl γ)) →+ (∀ α, expIdentity D (AlgebraicNumbersImpl (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
