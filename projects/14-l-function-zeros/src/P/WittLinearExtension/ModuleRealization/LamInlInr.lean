module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.NatAbs
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_18
open ResidueGeometry
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]

private theorem prodIdentityStep {I : Finset MixedAlphabetIndex} {x x' : W.M.F} (h : L2Filtration.IsOpposite x x') (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') {U : W.M.Sub Unit} (hU : U ∈ subInProof_66 W I) : L2Filtration.PairingsCancelAt x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, RenamingDisjointCondition I y → ∀ a, FiniteMassSubmoduleSystem.rank (U ⊓ y.step a) = FiniteMassSubmoduleSystem.rank U * FiniteMassSubmoduleSystem.rank (y.step a) := fun hy a => by
    have := stepWord hU (hy.existsMvPolynomialAeval hd.symm a)
    rwa [SubmoduleSystem.Sub.nIdentity, inf_comm, mul_comm] at this
  rw [L2Filtration.PairingsCancelAt, matrixEqMul_18 (indep hx), matrixEqMul_18 (indep hx'), h.eNNRealLeBall]
  ring

private theorem submoduleSize_5 {I : Finset MixedAlphabetIndex} {x x' : W.M.F} (h : L2Filtration.IsOpposite x x') (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') {S : W.M.Sub Unit} (hS : StepIntegrableCondition_2 W I S) : L2Filtration.PairingsCancelAt x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      L2Filtration.PairingsCancelAt x x' U ↔ L2Filtration.PairingsCancelAt (x.shift (-x.firstMoment)) (x'.shift (-(-x.firstMoment))) U := fun {U} => by
    rw [L2Filtration.PairingsCancelAt, L2Filtration.PairingsCancelAt, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_26]
    constructor <;> intro e <;> linarith
  have mass : totalRank (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FiniteMassSubmoduleSystem.subIffClosureSubset (h.natAbsInProof _) ?_ (fun U hU => shift.1 (prodIdentityStep h hx hx' hU)) hS)
  rw [L2Filtration.natAbsEqAdd, mass]
  ring

end PrimeNeZeroCondition_18

theorem lamInlInr : PrimeNeZeroCondition_18 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up totalDegreeIffEval
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.inlInr_11]
  obtain ⟨d, on⟩ := S.existsElimInrLam ok hN
  exact fun t => PrimeNeZeroCondition_18.submoduleSize_5 n.topInProof up totalDegreeIffEval (on.existsMvPolynomialAeval disjointElimBind t)

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
