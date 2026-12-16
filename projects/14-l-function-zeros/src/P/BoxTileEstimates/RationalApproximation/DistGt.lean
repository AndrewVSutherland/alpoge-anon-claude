module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.OneDivMulEqDivPowLePowIffLeftTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem distGt_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {x x' : w.A.M.F} {o : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G o)
    (hx' : w.IsHomogeneousSubalgebraCondition x' sc.G sc.G o) :
    sc.ω.EvalGtNcardCondition (1 / sc.T) fun P =>
      dist (w.A.reduceFiltration P (x ⊞₂ x')) (w.A.reduceFiltration P x ⊞₂ w.A.reduceFiltration P x') ≤ 4 * o + 1 / sc.T := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hT0Impl : 0 < sc.T := by linarith
  have hG0Impl : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
  set S : ℝ := sc.G + 1 with hSdef
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [hSdef]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hDepGtIdentity⟩ := w.cardPos_3 hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with hLogIdentity_4
  have hK : 0 < K := by positivity
  have hSmoothHypersurfacesEqIdx : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have realInProof_63 : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left hG0Impl.le sc.valuePos sc.addLeLog
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.hPowBound
    have hS2 : S ≤ 2 * sc.G := by rw [hSdef]; linarith
    have hPowEqPowLePowLeft_48 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have hG3 : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul hPowEqPowLePowLeft_48 hIndepGt hT0Impl.le (by positivity)
      nlinarith
    have coefficientNormMvPolynomial : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ hT0Impl.le hIndepGt 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 coefficientNormMvPolynomial (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have hPowEqLeRfl_2 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have hPowEqLeTrans_4 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have coefficientNormInProof_5 : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) hPowEqLeTrans_4
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [realInProof_63, div_le_div_iff₀ (mul_pos hK sc.ω.hValuePos_5) hT0Impl, one_mul, hLogIdentity_4, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have e3Impl : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [e3Impl]; linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (hDepGtIdentity sc.ω K hK) hSmoothHypersurfacesEqIdx ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [hLogIdentity_4]; field_simp; ring
  rw [hsq] at h1
  have h1Impl : dist (w.A.reduceFiltration P (y ⊞₂ z)) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.distBound_9 P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := RadialMetricAction.distBound x x' y z
  have a3 := RadialMetricAction.distBound (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) (w.A.reduceFiltration P x) (w.A.reduceFiltration P x')
  have a4Impl := w.distBound_9 P y x
  have ackBound_2 := w.distBound_9 P z x'
  have t := dist_triangle4 (w.A.reduceFiltration P (x ⊞₂ x')) (w.A.reduceFiltration P (y ⊞₂ z))
    (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) (w.A.reduceFiltration P x ⊞₂ w.A.reduceFiltration P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end ArtinLSeries.FullImpl.OneDivMulEqDivPowLePowIffLeftTheory
