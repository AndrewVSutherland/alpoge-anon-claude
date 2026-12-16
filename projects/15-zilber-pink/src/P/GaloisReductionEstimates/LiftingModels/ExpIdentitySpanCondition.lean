module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ValuationSubringAlgebraicNumbersNe {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {bindInProof : ℝ}
    (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → MixedSampleSpace → expIdentity w.D ω) : Prop where
  hBindLePow : bindInProof ≤ (sc.T ^ 5)⁻¹
  hCtxIdentity : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a
  card : (Fintype.card ν : ℝ) ≤ realInProof ^ 4
  hGt_2 : IsUniformLocal (fun o γ => X γ o)
  lamEqMatrixZMod : radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6
  inj : Function.Injective pos
  hGt : IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : quantitativeInProof p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbersImpl (pos α) / 4

def ExpIdentitySpanCondition (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ : Type} {ω : ℕ} (W : κ → MixedSampleSpace → expIdentity w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → expIdentity w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = boxSum Finset.univ fun i => s i • entropyFiltration (w.A.res p.1.P) (fun o => f i fun α => W α o)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
