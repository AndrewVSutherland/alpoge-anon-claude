module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def quantitativeInProof_12 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance quantitativeInProof_12.instNeZero_6 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (quantitativeInProof_12 S N N' α) :=
  ⟨by unfold quantitativeInProof_12; split_ifs <;> exact NeZero.ne _⟩

def submoduleExpIdentity_14 (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) :
    ∀ α, MixedSampleSpace → expIdentity w.D (quantitativeInProof_12 S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [quantitativeInProof_12, h]) (Y' α) else cast (by simp [quantitativeInProof_12, h]) (Y α)

def submoduleExpIdentity_15 (w : PairMemDomUpperData L) {κ ν : Type} {AlgebraicNumbersImpl : ν → ℕ} (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → MixedSampleSpace → expIdentity w.D ω) (α : κ) : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (pos α)) :=
  w.submoduleSubfieldZMod 1 (X (pos α)) fun o => -w.submoduleInProof_5 1 (W α) o

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
