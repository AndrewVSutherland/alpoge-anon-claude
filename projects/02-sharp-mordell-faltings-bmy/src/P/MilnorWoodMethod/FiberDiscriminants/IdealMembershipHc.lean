import P.MilnorWoodMethod.FiberDiscriminants.ExistsCoeffConditionMulSucc
import P.MilnorWoodMethod.FiberDiscriminants.IdealMembership
import P.MilnorWoodMethod.FiberDiscriminants.CofiniteSeparable
import P.MilnorWoodMethod.FiberDiscriminants.BijOnGtPts

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem idealMembershipHc : SubalgebraCoeffConditionCondition := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := existsCoeffConditionMulSucc hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.idealMembership_5 hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => cIdentity_27 hφ hf hc' hc⟩, hb.pts_2, fun d u hu =>
    ⟨cofiniteSeparable hk hφ hf hu, fun T => ⟨monicEqK hk u T, natDegreeEqK hk u T, hb.bijOnGtPts hk hφ hf hu⟩⟩⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
