import P.ResidueGeometry.WittVectorReduction.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

theorem topInProof_14 : PrimeNeZeroCondition_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GaussianGeometry.subgroupEquivNatAbsEq_2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBoundZeroLeOneLe := FiniteMassSubmoduleSystem.coneInProof_4 _ (W.rank_act h Unit) n.topInProof hx
  change L2Filtration.PairingsCancelOnSteps (h • n.up) (h • n.totalDegreeIffEval) (h • x) at comapBoundZeroLeOneLe
  rwa [hu, hd] at comapBoundZeroLeOneLe

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
