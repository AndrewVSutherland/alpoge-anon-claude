module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem powLeMatrix_32 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : conePairing (a ⊞₂ p) (a ⊞₂ s) = radius a ^ 2 + conePairing p s) (h2 : conePairing (a ⊞₂ p) a = radius a ^ 2)
    (h3 : conePairing (b ⊞₂ p) b = radius b ^ 2) (hab : radius b = radius a) :
    radius a ^ 2 - radius a * δ - radius (a ⊞₂ p) * ε ≤ conePairing p s := by
  have i1Impl := matrixBound (a ⊞₂ p) a b
  have i2Impl := matrixLeDist_2 b (a ⊞₂ p) (b ⊞₂ p)
  have i3Impl := matrixLeDist_2 (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [matrixIdentity b (a ⊞₂ p), matrixIdentity b (b ⊞₂ p), h3, hab] at i2Impl
  have hb0Impl := valueNonneg a
  have hδ : radius a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ radius a * δ := mul_le_mul_of_nonneg_left hd hb0Impl
  have hε : radius (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ radius (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (valueNonneg _)
  have a2 := abs_le.1 i2Impl
  have a3 := abs_le.1 i3Impl
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
