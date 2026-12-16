module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

def submoduleMatrixProjectiveVarieties (N : ℕ) {σ : Type} (AlgebraicNumbersImpl : σ → ℕ) : Option σ → ℕ := fun α => α.elim N AlgebraicNumbersImpl

instance instNeZeroAlgebraicNumbers (N : ℕ) [NeZero N] {σ : Type} (AlgebraicNumbersImpl : σ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (α : Option σ) :
    NeZero (submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (AlgebraicNumbersImpl γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)

def submoduleZMod_4 (v : ℤ) : MixedSampleSpace → expIdentity w.D N :=
  w.submoduleSubfieldZMod 1 divisorsImage.X fun o => (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o

def submoduleZMod_13 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), MixedSampleSpace → expIdentity w.D (submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl α) := fun α =>
  Option.rec (motive := fun α => MixedSampleSpace → expIdentity w.D (submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl α)) (submoduleZMod_4 divisorsImage v) (fun γ => divisorsImage.U γ) α

def submoduleZMod_64 {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr divisorsImage.j), i.2) o) fun _ => E i o

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
