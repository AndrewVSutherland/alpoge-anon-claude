module

public import P.GaloisReductionEstimates.LiftingModels.ENNRealLeMetric
public import P.GaloisReductionEstimates.LiftingModels.OnePointCone
import P.GaloisReductionEstimates.LiftingModels.Below

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (subgroupMulAction)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
theorem massSubgroupZMod (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) : Nonempty (LiftingModel D η l G) := by
  obtain ⟨T⟩ := subgroupMulAction (D.B evenEmbedding).matrixEqRange _ _ fun g => (subgroupZModEqRangeRenaming h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle T h hG).measurableSetEqIoc T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
