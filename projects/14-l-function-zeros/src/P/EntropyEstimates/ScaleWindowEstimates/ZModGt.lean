module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMatrix
public import P.EntropyEstimates.ScaleWindowEstimates.TowerConstants
public import P.EntropyEstimates.ScaleWindowEstimates.Split

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem zModGt_42 (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    ParWidthFactorialBoundTestData c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.AtTopMeasureCondition sc (2 ^ k)
        (ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.tendstoGtElimDistinct i).indicator 1 μ))
      (B : MixedSampleSpace → ZMod (2 ^ k)), IsUniformLocal B →
      dist (projFixedByStabilizer (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • entropyFiltration w.A.toGaussianGeometry fun o => (B o).val / 2 ^ sc.n))
        (entropyFiltration w.A.toGaussianGeometry fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := ZeroFreeHalfPlane.inlMemCone hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g hAddLeFoldl h3 h1 k hk hlowImpl hupImpl J B hB
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hMonoIdentity_21 : ParWidthFactorialBoundTestData 6 sc g := ParWidthFactorialBoundTestData.mono (le_max_right _ _) hAddLeFoldl
  have hMonoIdentity_25 : ParWidthFactorialBoundTestData cF sc g := ParWidthFactorialBoundTestData.mono (le_max_left _ _) hAddLeFoldl
  have he0 : 0 < sc.e := sc.valuePos
  have hValueNonneg_40 : sc.e ≤ (sc.T ^ 6)⁻¹ := hMonoIdentity_21.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  set W := w.A.toGaussianGeometry with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h2InProof_4 : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have hPowEqLeSelfPow_8 : sc.T ^ 6 ≤ g.β := hMonoIdentity_21.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := by
    have h1Impl : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hY0Impl : 0 ≤ sc.Y := by linarith [sc.logLe]
  have hLowIdentity_9 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [h2InProof_4]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hY0Impl _)) hlowImpl
  have hIsSaturatedIdentity := TruncCoeSumTheory.towerConstantsEqConeRange g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((TruncCoeSumTheory.towerConstants_8 g sc.n).trunc (TruncCoeSumTheory.towerConstants_8 g sc.n).n).of_applyInProof →
      ∀ J' : w.AtTopMeasureCondition sc ((q₀ : ℕ) ^ k) a,
        conePairing (J'.Y B) (entropyFiltration W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g hMonoIdentity_25 q₀ (by rw [h2InProof_4]; linarith) g.K (TruncCoeSumTheory.towerConstants_8 g sc.n)
      (TruncCoeSumTheory.towerConstantsLeN g sc.n) (by rw [h2InProof_4]; exact h1) k sc.n (TruncCoeSumTheory.towerConstantsLeN g sc.n) hk
      hLowIdentity_9 (by rw [h2InProof_4]; exact hupImpl) J' B hB
  have submoduleZMod_126 : conePairing (J.Y B) (entropyFiltration W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (TruncCoeSumTheory.coneRange_3 g sc.n) hIsSaturatedIdentity.symm J
  have hu := ValNatCastOfLtNatCastEqNatCastIffTheory.zModGt_3 hk hB
  have logHeightInProof_8 := ValNatCastOfLtNatCastEqNatCastIffTheory.zModIdentity_30 W hk B
  have hF0 := ZeroFreeHalfPlane.powEqZMod_3 W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have hExpIdentity_4 := SqEqSqDistLeMulTheory.distLeMatrix_19 (W := W) hu (J.Y B) hρ
  rw [logHeightInProof_8, Real.coe_toNNReal _ (by positivity)] at hExpIdentity_4
  rw [hF0]
  refine hExpIdentity_4.trans ?_
  rw [← hF0]
  have hA := (indepIff.1 hu).1
  have zeroRe_2 : radius (entropyFiltration W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [radius_sq_entropyFiltration_eq_entropy hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hB
  have hip := PairMemDomUpperData.AtTopMeasureCondition.matrixInProof_235 w J hB
  have e1 := TruncCoeSumTheory.coneRangeEqMul g sc.n
  have e2 := TruncCoeSumTheory.coneRangeEqMul_2 g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have hM0Impl : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le
  have hFlipConditionBound : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have polynomialInProof_121 : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTBound_2
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hT0Impl]
      nlinarith
    rw [hinv] at hb
    linarith
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have subgroupInProof_18 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have h6Impl : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hValueNonneg_40 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ hT0Impl]
    nlinarith
  have hnuImpl : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have hk1Impl : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hHuIdentity_2 : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [polynomialInProof_121, hHuIdentity_2]
  set g2 := radius (J.Y B) ^ 2 with cidxInProof
  have hAddEqAbsLe : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have hAbsLeIdentity_7 : sc.n * M - 100 * (sc.e * sc.T) ≤ conePairing (J.Y B) (entropyFiltration W B) := by linarith [(abs_le.1 hip).1]
  have hPowIdentity_37 : 0 ≤ g2 := by positivity
  have hAddEqBy_121 : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (hFlipConditionBound.trans hLogIdentity_3)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTBound_2
      linarith
    linarith
  have hdivImpl : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) hT0Impl]
    have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right hAddEqBy_121 hT0Impl.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left hTT (by positivity)
  rw [zeroRe_2]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [submoduleZMod_126, hdivImpl, hAddEqAbsLe, hAbsLeIdentity_7, hk1Impl, hE, hnuImpl]

end ArtinLSeries.Filter
