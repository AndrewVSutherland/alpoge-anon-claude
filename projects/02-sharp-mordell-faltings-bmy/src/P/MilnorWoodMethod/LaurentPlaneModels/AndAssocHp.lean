import P.MilnorWoodMethod.LaurentPlaneModels.ExistsCard
import P.MilnorWoodMethod.LaurentPlaneModels.PtsEqCard
import P.MilnorWoodMethod.LaurentPlaneModels.RootMultiplicityEqK
import P.MilnorWoodMethod.LaurentPlaneModels.BallIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem andAssocHp : ModelConditionCondition_11 := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := existsMvPolynomial_7 hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' hNeInProof h ε hε => H.toCommGroupTopologicalSpaceOpenData.ballIdentity_3 hp hp' hNeInProof h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.toCommGroupTopologicalSpaceOpenData.ptsEqCard hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.valueNeZero_71 hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.topIdentityCardBound hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, hbrImpl⟩ := H.existsCard_6 hL hE hβ
    rw [hloc.ptsEqCard H hL.detIdentityZeroLeOne]
    exact ⟨hbrImpl, hloc.rootMultiplicityEqK H hL.detIdentityZeroLeOne hP.countInProof_6 hc hg⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
