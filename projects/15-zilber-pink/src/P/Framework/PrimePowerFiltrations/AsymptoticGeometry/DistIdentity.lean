module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace RadialMetricAction
variable {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
open IsCompleteCAT0

theorem matrixIdentity_620 (z x y : X) : conePairing z (mid x y) = conePairing z (x ⊞₂ y) / 2 := by
  rw [midIdentity, matrixIdentity_2]; push_cast; ring

theorem midEqDist (x y : X) :
    radius (mid x y) ^ 2 = (radius x ^ 2 + radius y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [midIdentity, valuationIdentity_3, mul_pow, powEqMatrix, integrableOnEqIoi]; push_cast; ring

theorem distIdentity_54 {z x y : X} (e : conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have hcnImpl : dist z (geodesicPoint x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := matrixIdentity_620 z x y
    rw [e] at h1
    have h2 := midEqDist x y
    simp only [conePairing] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := distIdentity_60 (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ hcnImpl
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (geodesicPoint z x (1 / 2)) (geodesicPoint z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [RadialMetricAction.distIdentity, midIdentity_2 x z, midIdentity_2 y z, hm']; push_cast; ring

end RadialMetricAction

end ArithmeticProofFramework
