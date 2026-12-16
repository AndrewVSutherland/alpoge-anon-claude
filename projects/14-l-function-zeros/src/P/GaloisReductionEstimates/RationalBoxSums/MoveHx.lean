module

public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {A : ArithmeticGaussianGeometry}

theorem QuantitativeCondition.valueEqZero_6 {u : A.M.F} (h : QuantitativeCondition A u) : u.firstMoment = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toGaussianGeometry.normIdentity hx).1

theorem QuantitativeCondition.smul {u : A.M.F} (h : QuantitativeCondition A u) (t : ℝ≥0) : QuantitativeCondition A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨PartitionPath.zero, ⟨∅, PartitionPath.aevalIff_6⟩, ?_⟩
    rw [RadialMetricAction.valueEqZero_3]
    exact A.toGaussianGeometry.valueEqZero_25
  · refine ⟨x.dilate t, ?_, A.toGaussianGeometry.scale t x ht hx⟩
    obtain ⟨I, hIdealDistinct⟩ := hx
    exact ⟨I, hIdealDistinct.evalIff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem setoidKer_2 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : QuantitativeCondition A (entropyFiltration A.toGaussianGeometry Z) := by
  exact ⟨_, setoidKer hZImpl, rfl⟩

theorem renamingConditionSubmodule (B : FamElimInrDepNilData) : QuantitativeCondition A (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) := by
  have hg : IsRenaming B.g.1 := B.g.2
  exact ⟨(PartitionPath.negativeStep ⊤ B.I).move B.g.1, (submoduleCondition B.I).move hg, (A.toGaussianGeometry.moveIdentity B.g (submoduleCondition B.I)).symm⟩

theorem QuantitativeCondition.topEqAlg (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : QuantitativeCondition A u) (h' : QuantitativeCondition A u') :
    dist ((A.pl ℓ).isUnitIffEval u) ((A.pl ℓ).isUnitIffEval u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', xIdentity_3 (A.toGaussianGeometry.normIdentity hx).1, xIdentity_3 (A.toGaussianGeometry.normIdentity hx').1]

theorem QuantitativeCondition.distIdentity_36 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : QuantitativeCondition A u)
    (h' : QuantitativeCondition A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).isUnitIffEval (t • u)) ((A.pl ℓ).isUnitIffEval (t • u')) = t * dist u u' := by
  rw [(h.smul t).topEqAlg hI ℓ (h'.smul t), RadialMetricAction.distIdentity]

end ZeroFreeHalfPlane
