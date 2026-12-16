module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic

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

structure NeZeroLeRflOfApplyCtxData (w : PairMemDomUpperData L) (c c₂ cF : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α))
    (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) where
  sc₂ : UltrafilterTendstoAtTopRepData
  inner : QuantitativeCondition_2 w sc sc₂ g c₂ cF
  lv : NeZeroLeRflOfApplyPhiData w c sc sc₂ g σ iA tA S q J X V Ps
  ctx : ∀ p ∈ Ps, ValuationSubringLogBoundTEqTEqData w c₂ cF sc₂ (logLeFloor g sc.T) sc.T σ p κ
  hCtxEqIA : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  hCtxEqFind : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T)
  hCtxIdentity : ∀ p (hp : p ∈ Ps), (ctx p hp).MeasurableConditionAlgebraic (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
