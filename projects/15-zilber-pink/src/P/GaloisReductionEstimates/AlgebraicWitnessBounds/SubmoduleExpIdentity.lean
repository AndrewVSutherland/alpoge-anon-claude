module
public import P.GaloisPrimeEstimates.ResidueVariableParts.Submodule
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def InvNonnegCondition {g : TendstoFinsetSumCondition} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → DepTauCardDepData g, (∀ τ', a (x, τ') = (A τ').of_applyInProof) ∧ (∀ τ', a (y, τ') = (B τ').of_applyInProof) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ ExpCondition_13 (A τ) (B τ) lo hi

def posInProof (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ ν : Type} [Fintype κ] {AlgebraicNumbersImpl : ν → ℕ} (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.surjectiveIffValuation p).T.toLatticeSystem.X :=
  (w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (X (pos α))) s)

def resInProof_3 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ ν : Type} [Fintype κ] {AlgebraicNumbersImpl : ν → ℕ} (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X (pos α))) t

open Classical in
def submoduleExpIdentity (w : PairMemDomUpperData L) {κ ν : Type} {AlgebraicNumbersImpl : ν → ℕ} (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → MixedSampleSpace → expIdentity w.D ω) : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.submoduleSubfieldZMod 1 (X γ) (w.submoduleInProof_5 1 (W h.choose)) else X γ

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
