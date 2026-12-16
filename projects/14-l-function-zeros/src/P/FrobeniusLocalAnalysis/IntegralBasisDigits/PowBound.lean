module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_650 (E : LocalResolutionData L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.firstMoment = 0) (hu : u.firstMoment = 0)
    (hvImpl : v.firstMoment = 0) (hu' : u'.firstMoment = 0) {ε : ℝ} (hwn : radius w ≤ E.Z) (submoduleZMod_125 : radius v ≤ E.Z)
    (hred : conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ conePairing u v) (hwv : -ε ≤ conePairing w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.isUnitIffEval (E.A • u)) ≤ E.S.b w (E.S.isUnitIffEval (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold LocalResolutionData.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have subringIdentity_57 : (E.A • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have mulRightInProof : (E.A • v).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hvImpl, mul_zero]
  have hmu' : (E.A • u').firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu', mul_zero]
  have hAddIdentityIdentity_3 : (E.A • u ⊞₂ E.A • v).firstMoment = 0 := by rw [L2Filtration.addIdentity, subringIdentity_57, mulRightInProof, add_zero]
  have h1 := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_115 E.S.res hw subringIdentity_57 mulRightInProof
  have h2 := ZeroFreeHalfPlane.distHy E.S.surjectiveIffValuation hw hw hAddIdentityIdentity_3 hmu'
  rw [dist_self, zero_mul, add_zero, ← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity] at h2
  have hruImpl : (E.S.res.resInProof (E.A • u)).shiftByNegFirstMoment = E.A • E.S.polynomialIdentity u := by
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, ZeroFreeHalfPlane.xIdentity_3]
    rw [L2Filtration.mulIdentity_2, (ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_2 _ u).1, hu, mul_zero]
  have hrv : (E.S.res.resInProof (E.A • v)).shiftByNegFirstMoment = E.A • E.S.polynomialIdentity v := by
    rw [ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity, ZeroFreeHalfPlane.xIdentity_3]
    rw [L2Filtration.mulIdentity_2, (ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_2 _ v).1, hvImpl, mul_zero]
  rw [hruImpl, hrv, RadialMetricAction.matrixIdentity_9, RadialMetricAction.matrixIdentity_9, RadialMetricAction.matrixIdentity_2, RadialMetricAction.valuationIdentity_3, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set aevalIdentity_14 : ℝ := E.Z ^ k with aevalIdentity_913
  set zp : ℝ := E.Z ^ (2 * k + 6) with sqrtInProof_37
  have hPowEqInvNonneg_2 : 1 ≤ aevalIdentity_14 := one_le_pow₀ (by linarith)
  have hPowEqPolynomial_2 : zp = aevalIdentity_14 ^ 2 * E.Z ^ 6 := by
    rw [sqrtInProof_37, aevalIdentity_913, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) hZImpl 2
  have hPowEqPowLePowLeft_17 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZImpl 4
  have hPowEqBy_392 : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) hZImpl 5
  have hPowEqPowMul_3 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos hZ0 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have hPowEqLeSelfPow : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_17 (pow_pos hZ0 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have hZ1 : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hPowEqBy_392 hZ0.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have hMulLeMulOfNonnegRightIdentity_41 := mul_le_mul_of_nonneg_right hPowEqInvNonneg_2 (pow_pos hZ0 6).le
  have hZpDistinct : 0 < zp := by positivity
  have hAlgebraMapNeRoot : 0 < zp⁻¹ := inv_pos.2 hZpDistinct
  have hMulEqDivEqMulInv : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hZpDistinct]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have hValueNonnegIdentity_22 : 0 ≤ radius w := RadialMetricAction.valueNonneg w
  have hValueNonnegIdentity_24 : 0 ≤ radius v := RadialMetricAction.valueNonneg v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity v) - a * a * conePairing u v + 2 * (a * radius v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * conePairing (E.S.polynomialIdentity u) (E.S.polynomialIdentity v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left hred (by positivity)
    have e2 : -(a * a * conePairing u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have e3Impl : a * radius v ≤ a * E.Z := mul_le_mul_of_nonneg_left submoduleZMod_125 ha0.le
    linarith
  have hD2Impl : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have e4 : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) hMulEqDivEqMulInv
      have e5 : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : radius w * Real.sqrt D ≤ E.g.β * aevalIdentity_14⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * aevalIdentity_14⁻¹ / 2 := by positivity
    have hDerivativeEqPos : radius w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZ0.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine hDerivativeEqPos.trans ?_
    rw [show E.g.β * aevalIdentity_14⁻¹ / 2 = Real.sqrt ((E.g.β * aevalIdentity_14⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (hD2Impl.trans ?_)
    rw [hPowEqPolynomial_2]
    have hAevalIdentityIdentity_19 : 0 < aevalIdentity_14 := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((aevalIdentity_14 ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (aevalIdentity_14 ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (aevalIdentity_14 ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (aevalIdentity_14 ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl1Impl : a * ε ≤ E.g.β * aevalIdentity_14⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, hPowEqPolynomial_2]
    have hAevalIdentityIdentity_19 : 0 < aevalIdentity_14 := by linarith
    rw [show E.g.β * E.Z * (aevalIdentity_14 ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * aevalIdentity_14⁻¹ * (E.Z / (aevalIdentity_14 * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * aevalIdentity_14⁻¹ / 4 = E.g.β * aevalIdentity_14⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hl2Impl : radius w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * aevalIdentity_14⁻¹ / 4 := by
    have : radius w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) hZ0.le
    refine this.trans ?_
    rw [ha, hPowEqPolynomial_2]
    have hAevalIdentityIdentity_19 : 0 < aevalIdentity_14 := by linarith
    rw [show E.Z * (E.g.β * E.Z * (aevalIdentity_14 ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * aevalIdentity_14⁻¹ * (E.Z ^ 2 / (aevalIdentity_14 * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * aevalIdentity_14⁻¹ / 4 = E.g.β * aevalIdentity_14⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hWEqSubtype : -(a * conePairing w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have h1Impl : E.S.b w (E.S.isUnitIffEval (E.A • u)) + a * conePairing w v - radius w * Real.sqrt D ≤
      E.S.b w (E.S.isUnitIffEval (E.A • (u ⊞₂ v))) := by
    rw [RadialMetricAction.boxIdentity]; exact h1
  have h2' : E.S.b w (E.S.isUnitIffEval (E.A • (u ⊞₂ v))) - E.S.b w (E.S.isUnitIffEval (E.A • u')) ≤
      radius w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [h1Impl, h2', hsq, hl1Impl, hl2Impl, hWEqSubtype]

end ArtinLSeries.LocalResolutionData.NLeMHantiTheory

end
