module

public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction

@[expose] public section

noncomputable section
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem matrixLeDist_10 (x x' z : X) : |conePairing x z - conePairing x' z| ≤ dist x x' * (radius x + radius x' + radius z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have k1Impl : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have k2Impl : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : conePairing x z - conePairing x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [conePairing, radius]; ring
  obtain ⟨hAbsLe, hAbsLe_2⟩ := abs_le.mp k1Impl
  obtain ⟨hAbsLe_4, hAbsLe_3⟩ := abs_le.mp k2Impl
  have m1 := mul_le_mul_of_nonneg_left he hd
  have prodEqMul := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [radius]
  constructor <;> nlinarith

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
