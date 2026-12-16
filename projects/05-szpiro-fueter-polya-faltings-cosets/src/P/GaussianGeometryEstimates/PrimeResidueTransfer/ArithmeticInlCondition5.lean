import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

namespace Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_4
open Arithmetic.E Arithmetic.E.InlCondition

theorem distLeMul_48 : SubmodulePrimesCondition_4 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHeightInProof_8 E hE)

theorem arithmeticInlCondition_4 : SubmoduleMConditionCondition_2 := fun _ _ => distLeMul_48

end Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_4
