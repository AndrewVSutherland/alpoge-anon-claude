module

public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IndepInjEqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModIdentity_25 (S : LogCondition_3) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : MixedSampleSpace → expIdentity D q) (hX : IsUniformLocal X) :
    ∃ Lt : RedData S D, eventProbability (fun o => ∃ j, (Lt.submoduleExpIdentity_2 o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, indepInProof_38, hf, hpr⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.expIdentityLeCard_11 hq X hX
  obtain ⟨subringInProof_10, squarefreeInProof_10, hEi⟩ := isRatLeSqrt
    (expIdentity D S.cardOnePoint × ((j : Fin S.r) → expIdentity D (S.N (j + 1))) × (Fin S.r → expIdentity D S.ForAllDataFrameCondition)) (Loc.evalEqZero indepInProof_38.1 indepInProof_38.2.1)
  have hI : Indep (fun o => f (X o) (W o)) subringInProof_10 :=
    hEi.symm.mono (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h
      rw [h.1, h.2]) (ExportDependsOnTheory.submoduleInjectiveSubmodule subringInProof_10)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (subringInProof_10 o).1, fun o => (subringInProof_10 o).2.1, fun o => (subringInProof_10 o).2.2,
    indepIff.mpr ⟨hf, squarefreeInProof_10, hI⟩⟩, hpr⟩

end ArtinLSeries.LocalResolutionData.IndepInjEqTheory

end
