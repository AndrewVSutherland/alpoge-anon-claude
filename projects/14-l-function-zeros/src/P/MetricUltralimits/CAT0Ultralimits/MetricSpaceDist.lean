module

public import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import P.MetricUltralimits.CAT0Ultralimits.PIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

private theorem distIdentity_127 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, IsCompleteCAT0 (X i)] :
    IsCompleteCAT0 (PiLp 2 X) where
  exists_mid_dist_sq_le x y := ⟨WithLp.toLp 2 fun i => IsCompleteCAT0.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [distIdentity_127, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => IsCompleteCAT0.distBound_20 _ _ _⟩

def metricSpaceDist (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (metricSpaceDist c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [IsCompleteCAT0 X] :
    IsCompleteCAT0 (metricSpaceDist c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := metricSpaceDist c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  exists_mid_dist_sq_le x y := ⟨IsCompleteCAT0.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (IsCompleteCAT0.distBound_20 (X := X) x y z) (sq_nonneg c.1)]⟩

namespace IsCompleteCAT0

theorem ofLpIdentity {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, IsCompleteCAT0 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (geodesicPoint x y t).ofLp i = geodesicPoint (x.ofLp i) (y.ofLp i) t := by
  rw [← SurjectiveMkSeparationQuotientTheory.pIdentity_9 (p := WithLp.toLp 2 fun j => geodesicPoint (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [distIdentity_127, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => dist_sq_geodesicPoint_le _ _ _ ht]

theorem pIdentityDist (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : geodesicPoint (X := metricSpaceDist c X) x y t = geodesicPoint (X := X) x y t :=
  (SurjectiveMkSeparationQuotientTheory.pIdentity_9 (X := metricSpaceDist c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (dist_sq_geodesicPoint_le (X := X) x y z ht) (sq_nonneg c.1)]).symm

end IsCompleteCAT0

end ArithmeticProofFramework
