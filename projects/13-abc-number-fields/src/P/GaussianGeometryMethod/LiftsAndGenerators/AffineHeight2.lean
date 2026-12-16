import P.GaussianGeometryMethod.LiftsAndGenerators.LiftGenerators

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)
open Arithmetic.E.RuleSystemTransfer (depInProof_3 DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (matrixInProof_2 dep) := ⟨Prod.snd⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
