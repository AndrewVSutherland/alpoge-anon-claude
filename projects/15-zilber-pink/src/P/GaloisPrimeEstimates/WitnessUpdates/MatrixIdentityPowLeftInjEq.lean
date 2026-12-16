module
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locIdentity_8 (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : mixedRenamingGroup, moveVar g (X x) = w.submoduleSubfieldZMod 1 (X x) (fun o => u * w.submoduleInProof_5 1 (X y) o) ∧
      ∀ γ, γ ≠ x → moveVar g (X γ) = X γ := by
  let Z : MixedSampleSpace → (∀ γ : {γ // γ ≠ x}, expIdentity w.D (AlgebraicNumbersImpl γ)) := fun o γ => X γ o
  have hsplit : IsUniformLocal (pairVariables (X x) Z) := submoduleIndep hX (Equiv.piSplitAt x fun γ => expIdentity w.D (AlgebraicNumbersImpl γ))
  obtain ⟨hXIdentity_6, -, hind⟩ := indepIff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, expIdentity w.D (AlgebraicNumbersImpl γ)) → expIdentity w.D (AlgebraicNumbersImpl x) ≃ expIdentity w.D (AlgebraicNumbersImpl x) := fun z =>
    Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl x) (u * lieLeNorm (w.linearIndependentMemSubmodule 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := locIdentity_5 hXIdentity_6 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem artinLSeriesLocalResolutionData_4 (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal fun o γ => X γ o) (x : ν) : IsUniformLocal (X x) :=
  (indepIff.1 (submoduleIndep hX (Equiv.piSplitAt x fun γ => expIdentity w.D (AlgebraicNumbersImpl γ)))).1

theorem matrixIdentityPowLeftInjEq {w : PairMemDomUpperData L} (g : mixedRenamingGroup) (y : w.W.M.F) : radius (g • y) = radius y := by
  have h := matrixIdentity_11 g y y
  rw [matrixEqPow, matrixEqPow] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory
