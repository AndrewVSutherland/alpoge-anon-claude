module

public import P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [IsCompleteCAT0 X]

theorem distBoundDropGt (γ : ℝ≥0 → X) (s : ℝ≥0) : IsGeodesicallyConcave fun n => distInProof_2 γ n s := by
  intro x y t ht
  have hcnImpl := dist_sq_geodesicPoint_le x y (γ s) ht
  have ht0Impl : 0 ≤ t := ht.1
  have ht1Impl : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [distInProof_2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (geodesicPoint x y t)]
  nlinarith

theorem DistLimUnderCondition.leOfTendstoOfTendstoConstMul_2 (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) := by
  intro x y t ht
  have hl := ((h.tendstoDist x).const_mul (1 - t)).add ((h.tendstoDist y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.tendstoDist (geodesicPoint x y t))
    fun s => distBoundDropGt γ s x y t ht

end IsCompleteCAT0
end ArithmeticProofFramework
