import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def arithmeticAllDegreesForm_10 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixInProof_190 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  matrixInProof_83 (fun _ : Unit => false) (fun _ => true) t w

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
