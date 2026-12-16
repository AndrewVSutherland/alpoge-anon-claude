module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisReductionEstimates.LiftingModels.HuMove

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.ToExtIsDenseTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem algebraMapMemCardIdentity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal (pairVariables Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, QuantitativeImpl.QuantitativeCondition h u' ∧ L2Filtration.IsOpposite (t • entropyFiltration h.W Z) u' ∧
      (∀ y : h.W.M.F, IsFixedByStabilizer Z y → L2Filtration.PairingsCancelOnSteps (t • entropyFiltration h.W Z) u' y) ∧
      ∀ y : h.W.M.F, IsPolarToInvariants y → IsFixedByStabilizer Z' y → L2Filtration.PairingsCancelOnSteps (t • entropyFiltration h.W Z) u' y := by
  haveI : h.W.IsDense := h.isDense
  obtain ⟨evalFinrankIdentity, hIs, onePointInfty_2⟩ := IsUniformLocal.rangeIdentity hZImpl.computableGt hZImpl.pEqZero
  have htop : evalFinrankIdentity.top h.W = entropyFiltration h.W Z := FamElimInrDepNilData.Is.top (W := h.W) hIs
  have ihInProof_2 : L2Filtration.IsOpposite (entropyFiltration h.W Z) (evalFinrankIdentity.existsCharZeroIsAlgClosed h.W) := by
    rw [← htop]
    exact FamElimInrDepNilData.topInProof (W := h.W) evalFinrankIdentity
  refine ⟨t • evalFinrankIdentity.existsCharZeroIsAlgClosed h.W, (ZeroFreeHalfPlane.Field.QuantitativeImpl.renamingConditionSubmodule evalFinrankIdentity).smul t, ihInProof_2.smul t, ?_, ?_⟩
  · intro y hy
    have hk : L2Filtration.PairingsCancelOnSteps (entropyFiltration h.W Z) (evalFinrankIdentity.existsCharZeroIsAlgClosed h.W) y := by
      rw [← htop]
      exact FamElimInrDepNilData.topInProof_3 (W := h.W) (IsFixedByStabilizer.on hy (le_of_eq hIs.symm))
    exact ihInProof_2.smulStepCondition hk t
  · intro y _ hy
    have hk : L2Filtration.PairingsCancelOnSteps (entropyFiltration h.W Z) (evalFinrankIdentity.existsCharZeroIsAlgClosed h.W) y := by
      rw [← htop]
      exact FamElimInrDepNilData.lamInProof_4 (W := h.W) (IsFixedByStabilizer.existsMvPolynomialAeval (W := h.W) hy onePointInfty_2)
    exact ihInProof_2.smulStepCondition hk t

end ArtinLSeries.LamDenseIsDenseLamData.ToExtIsDenseTheory
