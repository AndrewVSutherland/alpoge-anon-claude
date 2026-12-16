module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

theorem topInProof_14 : PrimeNeZeroCondition_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GaussianGeometry.subgroupEquivNatAbsEq_2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBoundZeroLeOneLe := FiniteMassSubmoduleSystem.coneInProof_4 _ (W.rank_act h Unit) n.topInProof hx
  change L2Filtration.PairingsCancelOnSteps (h • n.up) (h • n.totalDegreeIffEval) (h • x) at comapBoundZeroLeOneLe
  rwa [hu, hd] at comapBoundZeroLeOneLe

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
