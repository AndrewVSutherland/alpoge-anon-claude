module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.PrimeDigitElements.IsRatLeSqrt
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory.PowLeLeInvMulIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logEqExp (E : LocalResolutionData L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.algebraMapInProof ^ 4 ≤ E.Z := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have ncardInProof_6 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
  have hd1Impl : 1 ≤ Fintype.card E.w.D := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.oneLeCard E.w
  have hCardEqFinrankPos : (Fintype.card E.w.D : ℝ) ≤ E.w.algebraMapInProof := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.cardLeAlgebraMap E.w
  have hOneLeC_2 : (1 : ℝ) ≤ E.w.algebraMapInProof := le_trans (by exact_mod_cast hd1Impl) hCardEqFinrankPos
  have hAlgebraMapEqLogBound := E.algebraMapLeS
  refine ⟨hZImpl, ncardInProof_6, ?_, hd1Impl, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact hCardEqFinrankPos.trans (le_trans (le_self_pow₀ hOneLeC_2 (by norm_num)) hAlgebraMapEqLogBound)
  · exact le_trans (pow_le_pow_right₀ hOneLeC_2 (by norm_num)) hAlgebraMapEqLogBound

theorem logBound (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hMulEqLeSelfPow, -, -, -, hPowEqLeMulOfOneLeRight⟩, -⟩ := E.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  refine ⟨hAddBound_15, le_mul_of_one_le_left (by linarith) hAddBound_15, le_mul_of_one_le_right (by linarith) coefficientNormInProof,
    le_trans (le_self_pow₀ hBaseIdentity_4 (by omega)) hMulEqLeSelfPow, hMulEqLeSelfPow, hArithmeticActionMemSubmodule, hPowEqLeMulOfOneLeRight⟩

theorem oneLePow_21 (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨hZImpl, ncardInProof_6, -, -, -, -⟩ := logEqExp E
  obtain ⟨-, hMulEqLeMulOfOneLeLeft_2, -, hLogBound_125, -, -, -⟩ := logBound E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hByIdentity_108 : 100 ≤ E.sc.lo := by linarith
  have hPowEqLeSelfPow_63 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowIdentity_918 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.hPowBound_9
  have huP : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.hPowBound_21
  have hByIdentity_268 : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at hPowIdentity_918
      nlinarith
    · exact h
  have hLogEqBy_321 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have logNumberField_4 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) huP
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.hLogLeSqrt_2
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have hValueNeZero_23 : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hZImpl
  refine ⟨hByIdentity_268, ?_, hPowEqLeSelfPow_63.trans hPowIdentity_918, hByIdentity_108⟩
  have hSubEqBy_14 : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast hByIdentity_268
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left hLogEqBy_321 hSubEqBy_14
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem powBoundInProof_17 (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, ncardInProof_6, -, -, -, -⟩ := logEqExp E
  obtain ⟨-, -, -, -, -, -, hPowEqLeMulOfOneLeRight⟩ := logBound E hcR
  obtain ⟨-, -, hPropDecidable, -⟩ := oneLePow_21 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.expLeAdd
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.existsComputableEffectiveCase P' hP').1.trans (E.sc.existsComputableEffectiveCase P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem powBoundInProof_1162 (E : LocalResolutionData L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, ncardInProof_6, -, -, -, -⟩ := logEqExp E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem addSubmonoidIffCoeff (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) {m r : ℕ} (realInProof_34 : (m : ℝ) ≤ E.Z) (realInProof_42 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨hZImpl, -, -, -, -, -⟩ := logEqExp E
  obtain ⟨-, hLeInvMulIff_2, -, -⟩ := oneLePow_21 E hcR
  have hPowEqLeCeil_17 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have hPowEqLeCeil_10 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hPowEqCeilLtAddOne_4 : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hAddEqCeilLtAddOne_6 : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hLeInvMulIff : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hPowEqMulLeMul_14 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul hLeInvMulIff_2 realInProof_42 hr0 (by positivity)
  have hAddEqMulLeMul_3 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) realInProof_34 hm0 (by positivity)
  have hPowEqLeTrans_7 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have hPowEqPowLePowRight_6 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have hPowEqLeSelfPow : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left hZImpl hPowEqLeTrans_7
  have hPowEqPowLePowLeft_17 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left hZImpl (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem cardLePow_17 (E : LocalResolutionData L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (hq0Impl : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨hZImpl, ncardInProof_6, hAddLeZ, -, cardinalInProof_2, -⟩ := logEqExp E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq0Impl
  have logInProof_150 : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have hLogLeS : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have hLogEqLogNonneg_15 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk hLogLeS hLogEqLogNonneg_15 (by positivity)
  have hPowEqLeTrans_7 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans hZImpl (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem powBoundInProof_1152 (E : LocalResolutionData L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨hZImpl, ncardInProof_6, -, -, -, -⟩ := logEqExp E
  have h1 := powBoundInProof_1162 E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem cardBound_196 (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) {m r : ℕ} (realInProof_34 : (m : ℝ) ≤ E.Z)
    (realInProof_42 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨hZImpl, ncardInProof_6, -, -, cardinalInProof_2, -⟩ := logEqExp E
  obtain ⟨hAddBound_15, hMulEqLeMulOfOneLeLeft_2, hMulEqLeMulOfOneLeRight_7, hLogBound_125, -, hArithmeticActionMemSubmodule, -⟩ := logBound E hcR
  obtain ⟨-, -, hPropDecidable, -⟩ := oneLePow_21 E hcR
  obtain ⟨-, hY⟩ := powBoundInProof_17 E hcR
  obtain ⟨-, hN2⟩ := addSubmonoidIffCoeff E hcR realInProof_34 realInProof_42
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have hPowEqLeTrans_7 : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have hSubalgebraEqUnfold : E.g.β ≤ (E.P : ℝ) ^ E.υ := hMulEqLeMulOfOneLeRight_7.trans (hLogBound_125.trans hPropDecidable)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (powBoundInProof_1152 E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ hAevalGtElim]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ filterInProof_54]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule hAevalGtElim.le
  nlinarith

theorem powLeQ_3 (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) {c m r : ℕ} (hc : c ≤ E.matrixInProof_11) (realInProof_34 : (m : ℝ) ≤ E.Z)
    (realInProof_42 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨hZImpl, ncardInProof_6, -, -, -, -⟩ := logEqExp E
  obtain ⟨hAddBound_15, -, -, -, hMulEqLeSelfPow, -, -⟩ := logBound E hcR
  obtain ⟨-, -, hPropDecidable, hByIdentity_108⟩ := oneLePow_21 E hcR
  obtain ⟨hLtOfMulLtMulLeft, hY⟩ := powBoundInProof_17 E hcR
  obtain ⟨-, hN2⟩ := addSubmonoidIffCoeff E hcR realInProof_34 realInProof_42
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ hBaseIdentity_4 hc).trans (hMulEqLeSelfPow.trans hPropDecidable)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem powLeCard_8 (E : LocalResolutionData L) (hcR : 1 ≤ E.matrixInProof_11) {c r : ℕ} (hc : c ≤ E.matrixInProof_11) (realInProof_42 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.algebraMapInProof ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨hZImpl, ncardInProof_6, hAddLeZ, -, cardinalInProof_2, hAlgebraMapEqBy_14⟩ := logEqExp E
  obtain ⟨hAddBound_15, hMulEqLeMulOfOneLeLeft_2, hMulEqLeMulOfOneLeRight_7, hLogBound_125, hMulEqLeSelfPow, hArithmeticActionMemSubmodule, -⟩ := logBound E hcR
  obtain ⟨-, -, hPropDecidable, hByIdentity_108⟩ := oneLePow_21 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hPowIdentity_918 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.hPowBound_9
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := pow_le_pow_right₀ hBaseIdentity_4 hc
      _ ≤ (E.P : ℝ) ^ E.υ := hMulEqLeSelfPow.trans hPropDecidable
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have filterInProof_54 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have hPowEqLeTrans_7 : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have h8Impl : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := hPowIdentity_918
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ filterInProof_54]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule hu0.le
    linarith
  · have h1 : E.w.algebraMapInProof ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul hAlgebraMapEqBy_14 hAddLeZ hP0.le (by linarith)
    linarith

end ArtinLSeries.IsGaloisIndicatorBiUnionApplyTheory.PowLeLeInvMulIffTheory

end
