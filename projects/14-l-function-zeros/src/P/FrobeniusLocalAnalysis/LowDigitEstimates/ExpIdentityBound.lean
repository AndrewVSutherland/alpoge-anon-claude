module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ValuationEqIdeal
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.HSLetITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityBound_6 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)), (∀ z, E.NumberFieldCloseLogHeightSetupData m r (q z)) →
      (∀ z, E.NumberFieldCloseLogHeightSetupData m r (q' z)) → E.LocalResolutionDataCondition X →
      ∃ X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q' z), E.LocalResolutionDataCondition X' ∧
        ∀ z, eventProbability (fun o => E.finrankBound r (X z) o ≠ E.finrankBound r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := LtDivMulAddMeasureRealUnionLeTheory.valuationEqIdeal (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ hAevalIdentity_56 hLeTransIdentity_64 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := hAevalIdentity_56
  haveI : ∀ z, Nonempty (Θ z) := hLeTransIdentity_64
  obtain ⟨W, indepInProof_38, hout⟩ := SubtypePiEquivPiProdPUnitTheory.existsSubmodule_34 Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (iffCardSubmoduleIndep.mp indepInProof_38).1 z

end ArtinLSeries.LocalResolutionData.HSLetITheory

end
