module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeSqrtPowLePowIffLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}


theorem distLeMatrix_15 (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (conePairing f (g ⊞₂ Θ) - conePairing f g - conePairing f Θ) := by
  have h1 := powEqMatrix (f ⊞₂ g) Θ
  have h2 := powEqMatrix f (g ⊞₂ Θ)
  have h3 := powEqMatrix f g
  have h4 := powEqMatrix g Θ
  have hd := integrableOnEqIoi ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have i1Impl := matrixBound ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have i2Impl := matrixBound f (f ⊞₂ g) Θ
  have i3Impl := ZeroSmulMetricSpaceTheory.matrixIdentity_31 f g
  have i4Impl := matrixBound (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have powBoundInProof_12 := matrixBound (f ⊞₂ g) g Θ
  have powDivisibility := ZeroSmulMetricSpaceTheory.matrixIdentity_31 g f
  have mulLePow_6 := ZeroSmulMetricSpaceTheory.matrixIdentity_31 Θ g
  rw [boxMidIdentityEq g f] at powDivisibility
  rw [boxMidIdentityEq Θ g] at mulLePow_6
  have c1 := matrixIdentity ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := matrixIdentity ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have c3Impl := matrixIdentity (g ⊞₂ Θ) (f ⊞₂ g)
  have ofNatCond := matrixIdentity (f ⊞₂ g) g
  have ofNatCond_2 := matrixIdentity (g ⊞₂ Θ) Θ
  have dvdRflAlg := matrixIdentity g f
  have dvdRflMk := matrixIdentity Θ g
  nlinarith

theorem distIdentity_103 (y : w.A.M.F) : dist 0 y = radius y := by
  have h := distIdentity_4 (0 : w.A.M.F) y
  rwa [xIdentity] at h

theorem distBound_74 (y y' : w.A.M.F) : radius y ≤ radius y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [distIdentity_103, distIdentity_103, dist_comm y' y] at h
  exact h

theorem matrixLeDist_4 (x y y' : w.A.M.F) :
    conePairing x y - conePairing x y' ≤ dist y y' * (2 * radius x + radius y + radius y') := by
  have e1 := integrableOnEqIoi x y
  have e2 := integrableOnEqIoi x y'
  have t1 : dist x y ≤ radius x + radius y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, distIdentity_103, distIdentity_103] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have t3Impl : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := distBound_74 y y'
  have n2Impl := distBound_74 y' y
  rw [dist_comm y' y] at n2Impl
  have hd0Impl := dist_nonneg (x := x) (y := y)
  have hd1Impl := dist_nonneg (x := x) (y := y')
  have hd2Impl := dist_nonneg (x := y) (y := y')
  have hn0Impl := valueNonneg x
  have hn1 := valueNonneg y
  have hn2 := valueNonneg y'
  have hBLeMax : dist x y' ≤ radius x + radius y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, distIdentity_103, distIdentity_103] at this
  have key : 2 * (conePairing x y - conePairing x y') = (radius y ^ 2 - radius y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have k1Impl : radius y ^ 2 - radius y' ^ 2 ≤ dist y y' * (radius y + radius y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have k2Impl : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg hd1Impl hd0Impl)]
  have k3 : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * radius x + radius y + radius y') :=
    mul_le_mul_of_nonneg_left (by linarith) hd2Impl
  nlinarith [mul_nonneg hd2Impl hn0Impl, mul_nonneg hd2Impl hn1, mul_nonneg hd2Impl hn2]

theorem submoduleMatrix_45 {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Y Z) {y : w.A.M.F} (hy : IsFixedByStabilizer Y y) :
    IsFixedByStabilizer Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem sqrtBound_3 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hPowEqPowLePowRight_50 : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hT0Impl _
  have hPBound_5 : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hsTImpl : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← hPBound_5, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 hT0Impl.le, Real.sqrt_one]
  have hSqrtEqSqrtPos : 0 < √T := Real.sqrt_pos.2 hT0Impl
  have hTT : √T * √T = T := Real.mul_self_sqrt hT0Impl.le
  have hPowEqLeTrans_3 : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← hsTImpl]
    field_simp
    nlinarith [hTT]
  have finsuppSingle_53 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [hPBound_5, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact hPowEqPowLePowRight_50
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have hs2Impl : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hPowEqZeroLe : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hPowEqPowLePowOfLeOne_8 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [hPBound_5]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have e3Impl : 36 / √T = 36 * (1 / √T) := by ring
    have e4 : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [hPBound_5]
    rw [e1, e2, e3Impl, hPowEqLeTrans_3, e4, hsTImpl]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have depCondition_6 : 14 / T = 14 * p ^ 8 := by rw [hPBound_5]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem addBound_243 (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := sqrtBound_3 T hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hsTImpl : √T * √T = T := Real.mul_self_sqrt hT0Impl.le
  have hSqrtEqSqrtPos : 0 < √T := Real.sqrt_pos.2 hT0Impl
  have hPowEqInvPow_2 : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hT0Impl.ne' hSqrtEqSqrtPos.ne']
    linear_combination 36 * hsTImpl
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← hPowEqInvPow_2]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have depCondition_6 : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem logBound_205 {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} (hT : TendstoNhdsCondition sc) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨logInProof_164, -, hEBound⟩ := hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) logInProof_164
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hTBound_2 : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := logInProof_164
  clear logInProof_164
  refine ⟨hTBound_2, ?_, ?_⟩
  · have memComplSingletonIff : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [memComplSingletonIff] at hEBound
    have hPowEqLeTrans_83 : (100 : ℝ) ≤ sc.T ^ 18 := le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by norm_num))
    have hPBound_4 : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hEBound hPBound_4.le
      rwa [inv_mul_cancel₀ hPBound_4.ne'] at this
    rw [le_div_iff₀ hT0Impl]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.valuePos, pow_pos hT0Impl 2, pow_pos hT0Impl 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt hT0Impl.le
    have hs2Impl : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) hT0Impl.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs2Impl (Real.sqrt_nonneg sc.T)]

end ArtinLSeries.ResidueFamilyEstimates.LeSqrtPowLePowIffLeftTheory
