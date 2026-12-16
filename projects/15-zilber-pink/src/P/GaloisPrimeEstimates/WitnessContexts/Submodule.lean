module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData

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

def spanUnivSubmodule (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α))
    {Θ : κ → Type} (V : ∀ α, MixedSampleSpace → Θ α) (subringMvPolynomial : w.W.M.F) (s : κ → valuationSubringInProof L → ℝ) (p : valuationSubringInProof L) : ℝ :=
  (w.surjectiveIffValuation p).b ((w.spanUniv_8 J X ⊞₂ subringMvPolynomial) ⊞₂ entropyFiltration w.W (fun o α => V α o))
    ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (fun α o => (p.1.ι (w.submoduleInProof_5 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def logCard_5 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → valuationSubringInProof L → ℝ) (p : valuationSubringInProof L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def submoduleInProof_115 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  normLeBoundedContinuousFunction w.W (fun α o => p.1.ι (w.submoduleInProof_5 1 (Y α) o)) t

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
