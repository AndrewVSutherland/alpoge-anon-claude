module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction IsCompleteCAT0
variable {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1)
include hm

theorem valueEqZero_13 (x : L2Filtration L) : x.shiftByNegFirstMoment.firstMoment = 0 := by
  rw [L2Filtration.shiftByNegFirstMoment, natAbsEqAdd, hm]; ring

theorem natAbsIdentity_6 (x : L2Filtration L) (c : ℝ) : (x.shift c).shiftByNegFirstMoment = x.shiftByNegFirstMoment := by
  simp only [L2Filtration.shiftByNegFirstMoment, natAbsIdentity, natAbsEqAdd, hm]
  congr 1; ring

theorem midEq (x : L2Filtration L) : x.shiftByNegFirstMoment.shiftByNegFirstMoment = x.shiftByNegFirstMoment := by
  show x.shiftByNegFirstMoment.shift (-x.shiftByNegFirstMoment.firstMoment) = x.shiftByNegFirstMoment
  rw [valueEqZero_13 hm, neg_zero, natAbsEqX]

theorem constEqZero_10 (c : ℝ) : (const c : L2Filtration L).shiftByNegFirstMoment = 0 := by
  rw [L2Filtration.shiftByNegFirstMoment, cardEqC, hm, ← natAbsEqConst, natAbsIdentity,
    show c + -(c * 1) = 0 by ring, natAbsEqX]

theorem matrixIdentity_23 (x y : L2Filtration L) : conePairing x.shiftByNegFirstMoment y.shiftByNegFirstMoment = conePairing x y - x.firstMoment * y.firstMoment := by
  simp only [L2Filtration.shiftByNegFirstMoment, matrixIdentity_33, matrixIdentity_26, natAbsEqAdd, hm]
  ring

theorem powIdentity_3 (x : L2Filtration L) : radius x.shiftByNegFirstMoment ^ 2 = radius x ^ 2 - x.firstMoment ^ 2 := by
  rw [← matrixEqPow, ← matrixEqPow, matrixIdentity_23 hm]; ring

theorem distIdentity_12 (x y : L2Filtration L) :
    dist x y ^ 2 = dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 + (x.firstMoment - y.firstMoment) ^ 2 := by
  rw [integrableOnEqIoi, integrableOnEqIoi, powIdentity_3 hm, powIdentity_3 hm, matrixIdentity_23 hm]; ring

theorem distBound_2 (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ dist x y := by
  have := distIdentity_12 hm x y
  nlinarith [dist_nonneg (x := x.shiftByNegFirstMoment) (y := y.shiftByNegFirstMoment), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.firstMoment - y.firstMoment)]

theorem distBound_72 (x : L2Filtration L) (c : ℝ) : radius x.shiftByNegFirstMoment ≤ dist x (const c) := by
  have h := distBound_2 hm x (const c)
  rw [constEqZero_10 hm] at h
  exact h

theorem rBound_2 (x : L2Filtration L) : radius x.shiftByNegFirstMoment ≤ radius x := by
  have h := distBound_72 hm x 0
  rw [← natAbsEqConst, natAbsEqX] at h
  exact h

theorem distEqPow_3 (x : L2Filtration L) (c : ℝ) :
    dist x (const c) ^ 2 = radius x.shiftByNegFirstMoment ^ 2 + (x.firstMoment - c) ^ 2 := by
  rw [distIdentity_12 hm, constEqZero_10 hm, cardEqC, hm, mul_one]
  rfl

theorem midLeDist (x y : L2Filtration L) :
    radius (mid x y).shiftByNegFirstMoment ^ 2 ≤ (radius x.shiftByNegFirstMoment ^ 2 + radius y.shiftByNegFirstMoment ^ 2) / 2 - dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 / 4 := by
  have h := distBound_20 x y (const ((x.firstMoment + y.firstMoment) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), distEqPow_3 hm, distEqPow_3 hm,
    distEqPow_3 hm, distIdentity_12 hm x y] at h
  nlinarith [sq_nonneg ((mid x y).firstMoment - (x.firstMoment + y.firstMoment) / 2)]

end L2Filtration
end ArithmeticProofFramework
