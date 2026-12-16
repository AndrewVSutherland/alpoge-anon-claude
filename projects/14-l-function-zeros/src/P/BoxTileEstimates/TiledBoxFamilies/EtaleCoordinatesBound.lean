module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

@[expose] public section

noncomputable section

namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory.RpowDefOfPosDivInvEqMulTheory

open ZeroFreeHalfPlane

theorem powBoundInProof_444 {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem powBoundInProof_1424 {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem tLePow_4 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have hZeroLtIffIdentity : 0 < Θ := by linarith
  have differentiableOnEqExp : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le hZeroLtIffIdentity]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos hZeroLtIffIdentity]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem powBoundInProof_1277 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (hT0Impl : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ hT0Impl hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem etaleCoordinatesBound {C etaleCoordinates subalgebraMatrixOfReal c m κ : ℕ} (hc : (4 * C + 6) * etaleCoordinates + 2 * C + 2 * subalgebraMatrixOfReal ≤ c) {sc : UltrafilterTendstoAtTopRepData} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (hExpBound_12 : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((etaleCoordinates : ℝ) / ε) ^ (2 * m) * sc.T ^ subalgebraMatrixOfReal ≤ N₁ ∧
      (N₁ : ℝ) * (etaleCoordinates : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * etaleCoordinates) * sc.T ^ (2 * subalgebraMatrixOfReal) ≤ q' := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hZeroLtIffIdentity : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hTBound_3 : 2 ≤ Θ := by linarith
  have hT0Impl : 0 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowIdentity_500 : sc.T ≤ Θ ^ Θ := tLePow_4 hΘ hExpBound_12
  have hc' : ((4 * C + 6) * etaleCoordinates + 2 * C + 2 * subalgebraMatrixOfReal : ℝ) ≤ c := by exact_mod_cast hc
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hEtaleCoordinatesEqCastNonneg : (0 : ℝ) ≤ etaleCoordinates := Nat.cast_nonneg etaleCoordinates
  have hCastNonnegIdentity_33 : (0 : ℝ) ≤ subalgebraMatrixOfReal := Nat.cast_nonneg subalgebraMatrixOfReal
  have hEtaleCoordinatesEqPowBound : (etaleCoordinates : ℝ) ≤ Θ ^ etaleCoordinates := powBoundInProof_444 hTBound_3 etaleCoordinates
  constructor
  · have hdivImpl : (etaleCoordinates : ℝ) / ε = etaleCoordinates * Θ ^ C := by
      rw [hε, Real.rpow_neg hFrameIdentity_4, div_inv_eq_mul, Real.rpow_natCast]
    have hA0Impl : 0 ≤ (etaleCoordinates : ℝ) / ε := by rw [hdivImpl]; positivity
    have hA : (etaleCoordinates : ℝ) / ε ≤ Θ ^ (C + etaleCoordinates) := by
      rw [hdivImpl, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right hEtaleCoordinatesEqPowBound (by positivity)
    have h1 : ((etaleCoordinates : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + etaleCoordinates : ℕ) : ℝ) * (2 * Θ)) :=
      powBoundInProof_1424 hOneStrictBound_2 hA0Impl hA (by push_cast; linarith)
    have h2 : sc.T ^ subalgebraMatrixOfReal ≤ Θ ^ ((subalgebraMatrixOfReal : ℝ) * Θ) := powBoundInProof_1277 hFrameIdentity_4 hT0Impl hPowIdentity_500 subalgebraMatrixOfReal
    have finsuppSingle_53 : 2 * (C : ℝ) + 2 * etaleCoordinates + subalgebraMatrixOfReal ≤ c := by nlinarith [mul_nonneg hC0Impl hEtaleCoordinatesEqCastNonneg]
    have hexpImpl : ((C + etaleCoordinates : ℕ) : ℝ) * (2 * Θ) + subalgebraMatrixOfReal * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 finsuppSingle_53) hFrameIdentity_4]
    calc ((etaleCoordinates : ℝ) / ε) ^ (2 * m) * sc.T ^ subalgebraMatrixOfReal
        ≤ Θ ^ (((C + etaleCoordinates : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((subalgebraMatrixOfReal : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg hT0Impl _) (Real.rpow_nonneg hFrameIdentity_4 _)
      _ = Θ ^ (((C + etaleCoordinates : ℕ) : ℝ) * (2 * Θ) + subalgebraMatrixOfReal * Θ) := (Real.rpow_add hZeroLtIffIdentity _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hexpImpl
      _ ≤ N₁ := hN₁
  · have realInProof_62 : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP hFrameIdentity_4]
      linarith
    have g1 : (etaleCoordinates : ℝ) ^ (2 * m) ≤ Θ ^ ((etaleCoordinates : ℝ) * (2 * Θ)) :=
      powBoundInProof_1424 hOneStrictBound_2 hEtaleCoordinatesEqCastNonneg hEtaleCoordinatesEqPowBound (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * etaleCoordinates) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * etaleCoordinates)) :=
      powBoundInProof_1424 hOneStrictBound_2 (by positivity) realInProof_62 (by norm_num)
    have continuousLinearMapInProof : sc.T ^ (2 * subalgebraMatrixOfReal) ≤ Θ ^ (((2 * subalgebraMatrixOfReal : ℕ) : ℝ) * Θ) :=
      powBoundInProof_1277 hFrameIdentity_4 hT0Impl hPowIdentity_500 _
    have finsuppSingle_53 : (4 * C + 6) * (etaleCoordinates : ℝ) + 2 * subalgebraMatrixOfReal ≤ c := by linarith
    have hexpImpl : (etaleCoordinates : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * etaleCoordinates) + ((2 * subalgebraMatrixOfReal : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 finsuppSingle_53) hFrameIdentity_4,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) hEtaleCoordinatesEqCastNonneg) (sub_nonneg.2 hOneStrictBound_2)]
    have hB : (etaleCoordinates : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * etaleCoordinates) * sc.T ^ (2 * subalgebraMatrixOfReal)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (etaleCoordinates : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * etaleCoordinates) * sc.T ^ (2 * subalgebraMatrixOfReal)
          ≤ Θ ^ ((etaleCoordinates : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * etaleCoordinates))
              * Θ ^ (((2 * subalgebraMatrixOfReal : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg hFrameIdentity_4 _)) continuousLinearMapInProof
              (pow_nonneg hT0Impl _) (mul_nonneg (Real.rpow_nonneg hFrameIdentity_4 _) (Real.rpow_nonneg hFrameIdentity_4 _))
        _ = Θ ^ ((etaleCoordinates : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * etaleCoordinates)
              + ((2 * subalgebraMatrixOfReal : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add hZeroLtIffIdentity, Real.rpow_add hZeroLtIffIdentity]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hexpImpl
    calc (N₁ : ℝ) * (etaleCoordinates : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * etaleCoordinates) * sc.T ^ (2 * subalgebraMatrixOfReal)
        = N₁ * ((etaleCoordinates : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * etaleCoordinates) * sc.T ^ (2 * subalgebraMatrixOfReal)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end ArtinLSeries.FullImpl.SysMeasurableSumTheory.RpowDefOfPosDivInvEqMulTheory

end
