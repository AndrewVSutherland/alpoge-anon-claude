module
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

theorem QuantitativeCondition.valueEqZero_6 {u : h.W.M.F} (hu : QuantitativeCondition h u) : u.firstMoment = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.normIdentity hx).1

theorem QuantitativeCondition.topInProof_2 {u : h.W.M.F} (hu : QuantitativeCondition h u) : IsPolarToInvariants u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact matrixCondition_6 hx

theorem QuantitativeCondition.smul {u : h.W.M.F} (hu : QuantitativeCondition h u) (t : ℝ≥0) : QuantitativeCondition h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨PartitionPath.zero, ⟨∅, PartitionPath.aevalIff_6⟩, ?_⟩
    rw [RadialMetricAction.valueEqZero_3]
    exact h.W.valueEqZero_25
  · refine ⟨x.dilate t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, hIdealDistinct⟩ := hx
    exact ⟨I, hIdealDistinct.evalIff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem setoidKer_2 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : QuantitativeCondition h (entropyFiltration h.W Z) := by
  exact ⟨_, setoidKer hZImpl, rfl⟩

theorem renamingConditionSubmodule (B : FamElimInrDepNilData) : QuantitativeCondition h (B.existsCharZeroIsAlgClosed h.W) := by
  have hg : IsRenaming B.g.1 := B.g.2
  exact ⟨(PartitionPath.negativeStep ⊤ B.I).move B.g.1, (submoduleCondition B.I).move hg, (h.W.moveIdentity B.g (submoduleCondition B.I)).symm⟩

theorem QuantitativeCondition.topEqAlg (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {u u' : h.W.M.F} (hu : QuantitativeCondition h u) (hu' : QuantitativeCondition h u') :
    dist ((h.surjectiveIffValuation p).isUnitIffEval u) ((h.surjectiveIffValuation p).isUnitIffEval u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', xIdentity_3 (h.W.normIdentity hx).1, xIdentity_3 (h.W.normIdentity hx').1]

theorem QuantitativeCondition.distIdentity_36 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {u u' : h.W.M.F} (hu : QuantitativeCondition h u)
    (hu' : QuantitativeCondition h u') (t : ℝ≥0) :
    dist ((h.surjectiveIffValuation p).isUnitIffEval (t • u)) ((h.surjectiveIffValuation p).isUnitIffEval (t • u')) = t * dist u u' := by
  rw [(hu.smul t).topEqAlg hI p (hu'.smul t), RadialMetricAction.distIdentity]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
