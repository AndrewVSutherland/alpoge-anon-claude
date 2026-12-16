import P.MilnorWoodMethod.LaurentPlaneModels.KIdentity
import P.MilnorWoodMethod.LaurentPlaneModels.SubmatrixIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem existsSpaceCofinite : LiftPairCondition_2 := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := existsSpace hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := existsSeparableToFinset H.cofinite
  obtain ⟨hS, hdegImpl⟩ := hloc.kIdentity_5 hΔ hk H.natDegree
  refine ⟨Δ, x, hS, hdegImpl, H.point, fun y hy => H.aEqZero hy, fun h => ⟨?_, H.submatrixIdentity_5 hL.detIdentityZeroLeOne hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨hmodImpl, hbdImpl⟩ := H.countSizeCoeff Δ y
  refine ⟨(hL.detIdentityZeroLeOne 1 _ _ hS).2.2.1 _ _ hmodImpl fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := hbdImpl β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra
