module
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.LogBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.TwoNeZeroSubmoduleElimLe
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem logBound_99 (p : valuationSubringInProof L) {Γ₁ : Type} {W₁ : MixedSampleSpace → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : IsPolarToInvariants Λ) (submoduleMatrix_219 : ResidueGeometry.IsFixedByStabilizer W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, MixedSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁) (hEi : MutuallyIndependent E) (s : κ → ℝ≥0) :
    (w.surjectiveIffValuation p).b (Λ ⊞₂ entropyFiltration w.W fun o α => V α o)
        ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s)) ≤
      (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := ToExtExtTheory.logBound_186 w p hW₁ hV hVW hΛ submoduleMatrix_219 hE hEi s
  have h2 := ToExtExtTheory.twoNeZeroSubmoduleElimLe w p hW₁ hV hVW hΛ submoduleMatrix_219 hE hEi s
  linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
