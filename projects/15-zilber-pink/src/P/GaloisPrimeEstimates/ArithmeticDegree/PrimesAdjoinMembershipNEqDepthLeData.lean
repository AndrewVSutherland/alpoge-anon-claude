module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ArithmeticDegree.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ArithmeticDegree.ExpPos
public import P.GaloisPrimeEstimates.ArithmeticDegree.LogLePrimes
public import P.GaloisPrimeEstimates.ArithmeticDegree.LogLePow
public import P.GaloisPrimeEstimates.DepthProfiles.PowLeT
public import P.GaloisPrimeEstimates.ArithmeticDegree.AlgebraMapIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.DepthProfiles.LogLeM

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure PrimesAdjoinMembershipNEqDepthLeData (w : PairMemDomUpperData L) (c c' subalgebraMatrixOfReal cH m : ℕ) (q₀ : Nat.Primes) where
  sc : UltrafilterTendstoAtTopRepData
  sc₁ : UltrafilterTendstoAtTopRepData
  g : TendstoFinsetSumCondition
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  adjoinMembership : ℕ → ℕ
  powIdentityMembership : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  hProdIdentity : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  hAdjoinMembershipEqProd : ∀ n, adjoinMembership n = w.m0 * N₀ * 2 ^ e n * v₁
  hAdjoinMembershipIdentity : powIdentityMembership = adjoinMembership (2 * m)
  hAdjoinMembershipPos : ∀ n, 0 < adjoinMembership n
  hPowIdentity_3 : v₁ = ⌈sc.T ^ subalgebraMatrixOfReal⌉₊
  hCardBound_2 : ∀ n ≤ 2 * m, sc.T ^ subalgebraMatrixOfReal * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  eqvInProof_4 : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  hLe_41 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * subalgebraMatrixOfReal + 3) * ℓ
  hMBound_3 : c' ≤ m
  hLe_19 : 2 ≤ ℓ
  powBoundInProof_17 : sc.Y ≤ 4 * sc.lo
  depthLe : w.RpowNonnegCondition c' sc g
  algebraMapLeS : w.algebraMapInProof ≤ ℓ
  hLogLeSqrt : Real.log sc.Y ≤ ℓ
  hMBound_2 : ℓ ≤ m
  hPowLeM_2 : ℓ ^ c ≤ m
  hLe_3 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  hPowLeExp : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  hExpBound_4 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  hPowBound_22 : (m : ℝ) ^ c' ≤ sc.T
  hPowBound_25 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ powIdentityMembership
  hLogLePow_4 : Real.log powIdentityMembership ≤ m * ℓ ^ 2
  hPowLeAdjoinMembership : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ adjoinMembership n ∧ Real.exp (ℓ ^ c) ≤ adjoinMembership n
  depthLe_3 : w.RpowNonnegCondition subalgebraMatrixOfReal sc g
  hPowBound_8 : sc.T⁻¹ ≤ g.η
  hPrimeDiscrEqOne : (q₀ : ℕ) ∈ identityFrobeniusPrimes L
  hSubalgebraBound : (q₀ : ℝ) ≤ sc.T
  monotoneLe_2 : g.K ≤ 2 * Lp
  hExpLeMul : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  hMulLeExp_4 : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  valuationCondition_7 : ∀ Q ∈ Qs, ValuationCondition L Q
  hPowStrictBound : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  hCardBound_9 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  hPowLeProd : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (subalgebraMatrixOfReal * (2 * m + 2)) ≤ N₀
  hCardBound_8 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  addBoundLeMul : (m : ℝ) ^ (c' * subalgebraMatrixOfReal) ≤ g.β
  coeffHeightLePow : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log powIdentityMembership +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hExpLeMul_3 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hLe_28 : sc.T ≤ T'
  hLe_30 : T'⁻¹ ≤ sc.e
  depthLe_2 : w.AlgebraMapCondition_4 cH sc g T'
  hPowBound_29 : (g.β * T') ^ cH ≤ sc.G
  hPowBound_23 : sc.τ ≤ (T' ^ cH)⁻¹
  hLe_29 : g.β⁻¹ ≤ sc.τ
  hPowBound_27 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ powIdentityMembership
  hPowLeNatural : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ adjoinMembership n
  hLogLeAdd : Real.log q₀ ≤ Lp * g.η + 7 / m
  realInProof_17 : g.η ≤ (m : ℝ)⁻¹
  logBound_34 : Real.log sc.T ≤ ℓ
  hLogBound_25 : Real.log (g.β * sc.T) ≤ ℓ
  hExpBound_2 : 2 ≤ Real.exp (Lp * g.η)
  hMulLePow : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem logBound_160 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : AlgebraMapCondition_11 L)
    (c c' subalgebraMatrixOfReal cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ identityFrobeniusPrimes L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : PairMemDomUpperData L) (P : PrimesAdjoinMembershipNEqDepthLeData w c c' subalgebraMatrixOfReal cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨matrixIdentityToLieHom, algebraMapInProof_150⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have hd1Impl : 1 ≤ matrixIdentityToLieHom := algebraMapInProof_150 ▸ Module.finrank_pos; obtain ⟨SubgroupTopCondition_3, hMatrixNonneg⟩ : ∃ n : ℕ, n = c' + subalgebraMatrixOfReal + 1 := ⟨_, rfl⟩
  obtain ⟨hPowEqBy_3, indepInProof_46⟩ : ∃ n : ℕ, n = 4 * (SubgroupTopCondition_3 + 1) + SubgroupTopCondition_3 * cH + c' * subalgebraMatrixOfReal + c' + subalgebraMatrixOfReal := ⟨_, rfl⟩
  obtain ⟨W, hWEqPolynomial⟩ : ∃ n : ℕ, n = (hPowEqBy_3 + SubgroupTopCondition_3) * (c' + subalgebraMatrixOfReal + cH) := ⟨_, rfl⟩
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ : ∃ n : ℕ, n = W + hPowEqBy_3 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨hDepthLe_9, hPointIdentity⟩ : ∃ n : ℕ, n = SubgroupTopCondition_3 * cH + SubgroupTopCondition_3 := ⟨_, rfl⟩
  obtain ⟨z1Impl, hz1Impl⟩ : ∃ n : ℕ, n = hDepthLe_9 * (matrixIdentityToLieHom + 1) := ⟨_, rfl⟩
  obtain ⟨powMemAddSubmonoid, hz3⟩ : ∃ n : ℕ, n = hDepthLe_9 * (3 * matrixIdentityToLieHom) := ⟨_, rfl⟩
  obtain ⟨finCasesExacts, hz4Impl⟩ : ∃ n : ℕ, n = hDepthLe_9 * (4 * matrixIdentityToLieHom + 1) := ⟨_, rfl⟩
  have hMulLeMulLeftIdentity_2 : z1Impl ≤ finCasesExacts := by rw [hz1Impl, hz4Impl]; exact Nat.mul_le_mul_left _ (by omega)
  have hMulLeMulLeftIdentity_3 : powMemAddSubmonoid ≤ finCasesExacts := by rw [hz3, hz4Impl]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨realInProof_150, hDepthLe_14⟩ : ∃ n : ℕ, n = (KerIsOfFinAddOrderRangeKerData + SubgroupTopCondition_3) * 20 + finCasesExacts + 1 := ⟨_, rfl⟩
  have hW1Impl : (hPowEqBy_3 + 1) * c' ≤ W := by rw [hWEqPolynomial]; exact Nat.mul_le_mul (by omega) (by omega)
  have hW2Impl : (hPowEqBy_3 + 1) * subalgebraMatrixOfReal ≤ W := by rw [hWEqPolynomial]; exact Nat.mul_le_mul (by omega) (by omega)
  have hW3 : (hPowEqBy_3 + SubgroupTopCondition_3) * cH ≤ W := by rw [hWEqPolynomial]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ SubgroupTopCondition_3 := by omega
  obtain ⟨hDepthLe_13, C, hC0Impl, consValFinOne⟩ :=
    algebraMapIdentity_71 L (A := (realInProof_150 : ℝ)) (by exact_mod_cast (by omega : 0 < realInProof_150))
  obtain ⟨w, hwCImpl⟩ := hW C; obtain ⟨BtImpl, hBt⟩ : ∃ n : ℕ, n = ⌈hDepthLe_13⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, dependsOnInProof_13⟩ := logLePrimes_3 L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨traceEnd, hbT⟩ : ∃ n : ℕ, n = (4 * B + 5) * matrixIdentityToLieHom + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = traceEnd * (hPowEqBy_3 + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = traceEnd * (BtImpl + 1 + W) := ⟨_, rfl⟩
  obtain ⟨MvPolynomialIsHomogeneousCondition_2, hDn⟩ : ∃ n : ℕ, n = p1 + p2 + traceEnd + 4 * B + 2 * subalgebraMatrixOfReal + 20 := ⟨_, rfl⟩
  refine ⟨MvPolynomialIsHomogeneousCondition_2, ?_⟩
  have hFilterIdentity_14 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ traceEnd) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : traceEnd ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hFilterIdentity_14.eventually (consValFinOne w hwCImpl), logLeM_2 (MvPolynomialIsHomogeneousCondition_2 : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + matrixIdentityToLieHom + ⌈w.algebraMapInProof ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.algebraMapInProof⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit hExistsPrimeLtAndLeTwoMulExp_2 hExistsPrimeLtAndLeTwoMulExp_3
  have hPowEqCalc : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have hMulIdentity_68 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have hDescFactorial : c' ≤ m := by omega
  have hdm : (matrixIdentityToLieHom : ℝ) ≤ m := by exact_mod_cast (by omega : matrixIdentityToLieHom ≤ m)
  have hLogEqBy_51 : w.algebraMapInProof ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.algebraMapInProof ^ 10⌉₊ ≤ m))
  have hCm : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have hLeCeilIdentity_4 : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have hExpIdentity_71 : Real.exp w.algebraMapInProof ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.algebraMapInProof⌉₊ ≤ m))
  have hMulIdentity_195 : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [hPowEqCalc]
  have hu0 : (0 : ℝ) < m := by linarith only [hPowEqCalc]
  have hGenEqBy : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have hValuationEqZeroLtIff_2 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have hule : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have logNumberField_4 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hPowEqCalc])
  have hPowIdentity_10 : (4 : ℝ) ≤ m := by linarith only [hPowEqCalc]
  have hPowIdentity_312 : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := NegLeNegIffLeInvMulIffTheory.mulLePow_41 hPowIdentity_10
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ traceEnd := ⟨_, rfl⟩
  rw [← hT] at hxm
  have coefficientNormInProof : 1 ≤ T := by rw [hT]; exact hGenEqBy traceEnd
  have hT0Impl : 0 < T := by linarith only [coefficientNormInProof]
  have hTleImpl : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ coefficientNormInProof h
  have hLtOfLtOfLeIdentity : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hT0Impl n
  have hPowEqOneLePow_35 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ coefficientNormInProof
  have logNumberField_3 : ∀ n : ℕ, n ≤ traceEnd → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact hule n traceEnd h
  have hPowOneIdentity : (m : ℝ) ≤ T := by have := logNumberField_3 1 (by omega); rwa [pow_one] at this
  have hPowEqZpowNonneg_2 : 200 ≤ T := by linarith only [hPowEqCalc, hPowOneIdentity]
  have hLogEqLeTrans_5 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := hTleImpl 1 n h; rwa [pow_one] at this
  have hPowIdentity_80 : (m : ℝ) ^ 3 ≤ T := logNumberField_3 3 (by omega); have hDepthLe_20 : (m : ℝ) ^ 4 ≤ T := logNumberField_3 4 (by omega)
  have hq0Impl : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have hOneLtIdentity_2 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have hLogLePow_13 : (q₀ : ℝ) ≤ T := hExistsPrimeLtAndLeTwoMulExp_3.trans (logNumberField_3 _ (by omega))
  have hPowIdentity_351 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (hule _ _ (by omega)).trans hExistsPrimeLtAndLeTwoMulExp_2
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q₀ := Real.log_nonneg hOneLtIdentity_2
  have hLogLeZ_3 : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log hq0Impl hExistsPrimeLtAndLeTwoMulExp_3; rwa [Real.log_pow] at this
  have hPowEqBy_66 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (hValuationEqZeroLtIff_2 (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := logNumberField_3 (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, hValueNonneg_21, hLe_62, hPowEqBy_14, hByIdentity_6, hSubBound_2, vAdd_7, hOneBound_37, hVrEqExp, hDepthLe_15, hDepthLe_10, hExpIdentity_10, hKL, htop, hExpEqBy_8,
    hLogEqBy_48⟩ := expPos_6 c c' hPowEqCalc hPowEqBy_66 hPowIdentity_351
  have hE0 : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have hEqImpl : Real.exp (Lp * η) ≤ q₀ :=
    hVrEqExp.trans (mul_le_of_le_one_right hq0Impl.le (by have h := one_div_pos.2 hT0Impl; linarith only [h]))
  have hIndepGt_2 : Real.exp (Lp * η) ≤ T := hEqImpl.trans hLogLePow_13
  have hE2Impl : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [hEqImpl, hExistsPrimeLtAndLeTwoMulExp_3, hValuationEqZeroLtIff_2 (2 * B)]
  obtain ⟨expInProof_157, hOneLeMul_2⟩ := NegLeNegIffLeInvMulIffTheory.eBound_6 (E := Real.exp (K * η)) (K := (K : ℝ)) hPowEqCalc hq0Impl hExistsPrimeLtAndLeTwoMulExp_3
    (logNumberField_3 _ (by omega)) (logNumberField_3 _ (by omega)) hExpEqBy_8 hLogEqBy_48
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (MvPolynomialIsHomogeneousCondition_2 : ℝ) * Real.log m := ⟨_, rfl⟩
  have hLogIdentity_75 : ∀ N : ℕ, N ≤ MvPolynomialIsHomogeneousCondition_2 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [logNumberField_4])
  have hDepthLe : ∀ N : ℕ, N ≤ MvPolynomialIsHomogeneousCondition_2 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) logNumberField_4).trans (hLogIdentity_75 N h)
  have hLe_53 : 2 ≤ ℓ := by have := hDepthLe 2 (by omega); push_cast at this; linarith only [this]
  have hLogEqLeTrans : 1 ≤ ℓ := by linarith only [hLe_53]
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith only [hLogEqLeTrans]
  have hContinuousEqContinuousConst : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have hPowEqLeSelfPow_21 : ℓ ≤ ℓ ^ c := le_self_pow₀ hLogEqLeTrans (by omega); have hLogEqLogLeSubOneOfPos_3 : ℓ ≤ m := hPowEqLeSelfPow_21.trans hContinuousEqContinuousConst
  have hMem_41 : (2 * subalgebraMatrixOfReal + 11 : ℝ) ≤ ℓ := by
    have := hDepthLe (2 * subalgebraMatrixOfReal + 11) (by omega); push_cast at this; linarith only [this]
  have hLogEqCastOne : Real.log m ≤ ℓ := by have := hLogIdentity_75 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have hLogIdentity_64 : Real.log q₀ ≤ ℓ := hLogLeZ_3.trans (hLogIdentity_75 _ (by omega))
  have hLogIdentity_157 : ∀ j : ℕ, traceEnd * j ≤ MvPolynomialIsHomogeneousCondition_2 → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact hLogIdentity_75 _ hj
  have hLogBound_37 : Real.log T ≤ ℓ := by have := hLogIdentity_157 1 (by omega); rwa [pow_one] at this
  have hLogIdentity_32 : Real.log (T ^ hPowEqBy_3 * T) ≤ ℓ := by rw [← pow_succ]; exact hLogIdentity_157 _ (by omega)
  have hPowEqPowBound_27 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := NegLeNegIffLeInvMulIffTheory.powBoundInProof_481 hValueNonneg_25 hLogEqLogLeSubOneOfPos_3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ hDepthLe_9)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (hPowEqOneLePow_35 hDepthLe_9)
  have hFinrankEqBy_18 : T ^ (-((realInProof_150 : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← algebraMapInProof_150]; exact NegLeNegIffLeInvMulIffTheory.powBoundInProof_477 coefficientNormInProof hd1Impl (by omega)
  obtain ⟨w', ω, PosDefCondition, hDepthLe_16, hDepthLe_18, hDepthLe_19, hPowEqLeMulOfOneLeRight, hDepthLe_11, hDepthLe_12, floorNatCast, hΛ⟩ := hxm ζ hFinrankEqBy_18 hζ1
  rw [Real.rpow_natCast] at hPowEqLeMulOfOneLeRight
  rw [← algebraMapInProof_150] at hΛ
  have hYW : T ^ W ≤ (PosDefCondition : ℝ) := (hTleImpl W realInProof_150 (by omega)).trans hPowEqLeMulOfOneLeRight; have hPowEqOneLePow_19 : 1 ≤ T ^ W := hPowEqOneLePow_35 W
  have hDepthLe_2 : (1 : ℝ) ≤ PosDefCondition := hPowEqOneLePow_19.trans hYW
  obtain ⟨hPowPos_4, hPowPos_3, hPowPos_5⟩ := NegLeNegIffLeInvMulIffTheory.powPos_7 (W := W) (BtImpl := BtImpl) (by linarith only [hPowEqZpowNonneg_2]) hDepthLe_2 hDepthLe_11
    (by rw [hBt]; exact Nat.le_ceil hDepthLe_13)
  have hMulIdentity_82 : (1 : ℝ) ≤ 2 * PosDefCondition := by linarith only [hDepthLe_2]
  have hLogIdentity_172 : Real.log (2 * (PosDefCondition : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log hPowPos_4 hPowPos_3).trans (hLogIdentity_157 _ (by omega))
  have hLogBound_41 : Real.log (2 * (PosDefCondition : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [hMulIdentity_82]) hPowPos_5).trans hLogIdentity_172
  have hPowEqPowLePowRight_15 : T ^ ((KerIsOfFinAddOrderRangeKerData + SubgroupTopCondition_3) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← hz1Impl] at hΛ
    exact NegLeNegIffLeInvMulIffTheory.addLeRes coefficientNormInProof hC0Impl (hCm.trans hPowOneIdentity) (by omega) hPowEqLeMulOfOneLeRight hΛ
  have naturalInProof_40 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (PosDefCondition : ℝ)) ≤ T := by
    push_cast; exact NegLeNegIffLeInvMulIffTheory.mulLeT (by linarith only [hPowEqCalc]) (hLogBound_41.trans hLogEqLogLeSubOneOfPos_3) hPowIdentity_80
  have hPowIdentity_111 : T ^ W ≤ T ^ KerIsOfFinAddOrderRangeKerData := hTleImpl _ _ (by omega)
  have hPowBound_107 : T ^ W ≤ ω.Λ := (hTleImpl _ _ (by omega)).trans hPowEqPowLePowRight_15
  have hcLT : w'.algebraMapInProof ^ 10 ≤ T := by rw [hDepthLe_18]; exact hLogEqBy_51.trans hPowOneIdentity
  rw [hζ] at hDepthLe_12
  obtain ⟨sc, sc₁, g, hDepthLe_8, hMulIdentity_26, hSubalgebraIdentity_9, hPowEqBy_5, hDepthLe_7, hMvPolynomialIdentity_26, hDepthLe_5, hDepthLe_6, hSubNeSubNeZero_2, hH1NeZero, hEncardEqLtOfLeOfLt, lamInProof_79, hFderivLeP, hLeTransIdentity_5,
    depthLe_4, hByIdentity_4, hHIdentity, hEqInProof_45, hToNatIdentity, hCardEqBy_6, hAddLeFoldl⟩ := FloorNatCastDivInvEqMulTheory.powLeT (hPowEqBy_3 := hPowEqBy_3) (KerIsOfFinAddOrderRangeKerData := KerIsOfFinAddOrderRangeKerData) (W := W) (hDepthLe_9 := hDepthLe_9) w' ω hPowEqZpowNonneg_2 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) floorNatCast naturalInProof_40
    (by linarith only [hLogBound_41, hLogEqLogLeSubOneOfPos_3, hPowOneIdentity]) hPowEqPowLePowRight_15 hValueNonneg_21 hLe_62 hOneLeMul_2 expInProof_157 hYW hPowBound_107 hDepthLe_12 hcLT
  have hP1 : (T ^ hPowEqBy_3 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTleImpl _ _ hW1Impl
  have hP2 : (T ^ hPowEqBy_3 * T) ^ subalgebraMatrixOfReal ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTleImpl _ _ hW2Impl
  have hdimLe : (T ^ hPowEqBy_3 * T ^ SubgroupTopCondition_3) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact hTleImpl _ _ hW3
  have sumCondition_5 : T ≤ T ^ SubgroupTopCondition_3 := hLogEqLeTrans_5 SubgroupTopCondition_3 hA1
  have hPowEqPowMul_6 : (T ^ SubgroupTopCondition_3) ^ cH ≤ T ^ hPowEqBy_3 := by rw [← pow_mul]; exact hTleImpl _ _ (by omega)
  have hPowIdentity_136 : w'.AlgebraMapCondition_4 cH sc g (T ^ SubgroupTopCondition_3) :=
    hCardEqBy_6 cH (T ^ SubgroupTopCondition_3) sumCondition_5 hPowEqPowMul_6 hdimLe
      (by rw [← pow_mul]; exact inv_anti₀ (hLtOfLtOfLeIdentity _) (hTleImpl _ _ (by omega)))
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨hPowEqBy_93, hPowBound_164⟩ := NegLeNegIffLeInvMulIffTheory.powBoundInProof_463 hPowIdentity_10 hOneLtIdentity_2 hExistsPrimeLtAndLeTwoMulExp_3
  rw [← hZImpl] at hPowEqBy_93 hPowBound_164
  have realInProof_34 : (m : ℝ) ≤ Z := by
    have := hule 1 4 (by omega); rw [pow_one] at this; exact this.trans hPowEqBy_93
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (PosDefCondition : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hMulIdentity_82 hPowEqOneLePow_19)
  have hLogEqLogLeLog : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left hLogIdentity_172 (by positivity)
  have hLogIdentity_217 : Real.log X ≤ Z := NegLeNegIffLeInvMulIffTheory.xLePow_16 hPowIdentity_10 hLogEqLogLeSubOneOfPos_3 hLogEqLogLeLog hPowEqBy_93
  obtain ⟨Qs, hQs, hXN, hNX⟩ := dependsOnInProof_13 Z X (hLeCeilIdentity_4.trans realInProof_34) hX1 hLogIdentity_217
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at hXN hNX
  have hMulPosIdentity_2 : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hDepthLe_4 : (0 : ℝ) < N₀ := by exact_mod_cast hMulPosIdentity_2
  obtain ⟨hCardNeZero, hDepthLe_17, hPosIdentity_6, hexpImpl⟩ :=
    NegLeNegIffLeInvMulIffTheory.expLeN (N := (N₀ : ℝ)) coefficientNormInProof hDepthLe_2 (by rw [← hX]; exact hXN)
  have hExpIdentity_17 : Real.exp (ℓ ^ c) ≤ N₀ := hexpImpl _ hContinuousEqContinuousConst
  have hcard : (Fintype.card w'.D : ℝ) = matrixIdentityToLieHom := by exact_mod_cast w'.cardEqFinrank.trans algebraMapInProof_150.symm
  have hcard1 : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast hd1Impl
  have hAlgebraMapIdentity_71 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.algebraMapInProof_5.hM0Pos
  have hLogIdentity_55 : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [hAlgebraMapIdentity_71]) (by rw [hDepthLe_19]; exact hMulIdentity_195)).trans hLogEqCastOne
  obtain ⟨e, v₁, adjoinMembership, hv₁, hqA, hAdjoinMembership_6, maxInProof_112, hAdjoinMembership_5, hLogEqBy_65, hAdjoinMembership_7, hAdjoinMembership_8⟩ :=
    NegLeNegIffLeInvMulIffTheory.adjoinMembershipIdentity_2 (a := subalgebraMatrixOfReal) hcard1 coefficientNormInProof hOneLtIdentity_2 w'.algebraMapInProof_5.hM0Pos hMulPosIdentity_2 hLogIdentity_55 hLogBound_37
  obtain ⟨powIdentityMembership, coeffInProof_55⟩ : ∃ n : ℕ, n = adjoinMembership (2 * m) := ⟨_, rfl⟩
  have hDepthLe_3 : (N₀ : ℝ) ≤ powIdentityMembership := by rw [coeffInProof_55]; exact hAdjoinMembership_7 _
  have hOneLeIffNeZeroIdentity_3 : (1 : ℝ) ≤ powIdentityMembership := (by exact_mod_cast hMulPosIdentity_2 : (1 : ℝ) ≤ N₀).trans hDepthLe_3
  have hLogEqBy_67 : Real.log powIdentityMembership ≤ m * ℓ ^ 2 := by
    have hv0Impl : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (hLtOfLtOfLeIdentity subalgebraMatrixOfReal)
    have hExpIdentity_7 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [hAlgebraMapIdentity_71]) (by positivity)) hv0Impl
    have h3 := hLogEqBy_65 (2 * m)
    push_cast at h3
    rw [coeffInProof_55, hAdjoinMembership_8]
    exact NegLeNegIffLeInvMulIffTheory.logLePow_42 hDepthLe_4 hExpIdentity_7 (by linarith only [hPowEqBy_93, hValuationEqZeroLtIff_2 4]) hX1 hcard1 hNX hPowBound_164
      (by rw [Real.log_pow]; exact hLogIdentity_75 _ (by omega)) hLogEqLogLeLog hLogEqLogNonneg_4 hLogIdentity_64 hu1 h3 hMem_41
  have hMatrixNonneg_5 : 0 ≤ Real.log powIdentityMembership := Real.log_nonneg hOneLeIffNeZeroIdentity_3
  have hMatrixLeT : Real.log powIdentityMembership ≤ T := (hLogEqBy_67.trans hPowEqPowBound_27).trans hPowIdentity_80
  have hCardEqBy_8 : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm hPowEqPowBound_27 (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, hDepthLe_20]
  have hCardEqBy_30 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← hZImpl, w'.cardEqFinrank, ← algebraMapInProof_150]
    calc (4 * Z) ^ matrixIdentityToLieHom ≤ ((m : ℝ) ^ (4 * B + 5)) ^ matrixIdentityToLieHom :=
          pow_le_pow_left₀ (by linarith only [hPowEqBy_93, hValuationEqZeroLtIff_2 4]) hPowBound_164 matrixIdentityToLieHom
      _ = (m : ℝ) ^ ((4 * B + 5) * matrixIdentityToLieHom) := by rw [← pow_mul]
      _ ≤ T := logNumberField_3 _ (by omega)
  have hPowEqBy_85 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← hZImpl]
    have := mul_le_mul_of_nonneg_right hMulIdentity_68 hu0.le
    linarith only [this, hPowIdentity_312, hPowEqBy_93]
  have hAlgebraMapEqBy_16 : w.algebraMapInProof ≤ ℓ := by
    calc w.algebraMapInProof = Real.log (Real.exp w.algebraMapInProof) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) hExpIdentity_71
      _ ≤ ℓ := hLogEqCastOne
  have hPowEqPowPos_3 : ∀ j : ℕ, 0 ≤ (T ^ hPowEqBy_3 * T) ^ j := fun j => (pow_pos (mul_pos (hLtOfLtOfLeIdentity hPowEqBy_3) hT0Impl) j).le
  have hPowEqPowPos_18 : 0 ≤ (T ^ hPowEqBy_3 * T ^ SubgroupTopCondition_3) ^ cH := (pow_pos (mul_pos (hLtOfLtOfLeIdentity hPowEqBy_3) (hLtOfLtOfLeIdentity SubgroupTopCondition_3)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ SubgroupTopCondition_3, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, adjoinMembership := adjoinMembership, powIdentityMembership := powIdentityMembership,
      n_eq := hMulIdentity_26, n₁ := hH1NeZero, ω₁ := hSubNeSubNeZero_2.trans hDepthLe_8.symm, T₁ := hEncardEqLtOfLeOfLt.trans hSubalgebraIdentity_9.symm,
      e₁ := lamInProof_79.trans hPowEqBy_5.symm, τ₁ := hFderivLeP.trans hDepthLe_7.symm, G₁ := hLeTransIdentity_5.trans hMvPolynomialIdentity_26.symm,
      lo₁ := depthLe_4.trans hDepthLe_5.symm, Y₁ := hByIdentity_4.trans hDepthLe_6.symm,
      hProdIdentity := hN₀, hAdjoinMembershipEqProd := hqA, hAdjoinMembershipIdentity := coeffInProof_55, hAdjoinMembershipPos := hAdjoinMembership_6, hPowIdentity_3 := by rw [hSubalgebraIdentity_9]; exact hv₁,
      hCardBound_2 := fun n _ => by rw [hSubalgebraIdentity_9]; exact maxInProof_112 n, eqvInProof_4 := fun n hn => hAdjoinMembership_5 hn,
      hLe_41 := fun n _ => hLogEqBy_65 n, hMBound_3 := hDescFactorial, hLe_19 := hLe_53,
      powBoundInProof_17 := by rw [hDepthLe_6, hDepthLe_5]; linarith only [hDepthLe_2], depthLe := hAddLeFoldl c' (by omega) hP1,
      algebraMapLeS := by rw [hDepthLe_18]; exact hAlgebraMapEqBy_16, hLogLeSqrt := by rw [hDepthLe_6]; exact hLogBound_41, hMBound_2 := hLogEqLogLeSubOneOfPos_3, hPowLeM_2 := hContinuousEqContinuousConst,
      hLe_3 := by rw [hEqInProof_45]; exact hPowEqBy_14, hPowLeExp := by rw [hEqInProof_45]; exact hDepthLe_10,
      hExpBound_4 := by
        rw [hHIdentity, hEqInProof_45, hToNatIdentity]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ hPowEqBy_3 * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ hPowEqBy_3 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ hPowEqBy_3 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (hLtOfLtOfLeIdentity hPowEqBy_3).le,
      hPowBound_22 := by rw [hSubalgebraIdentity_9]; exact logNumberField_3 c' (by omega),
      hPowBound_25 := by rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9]; exact (hDepthLe_17 _ (hPowEqPowPos_3 c') hP1).trans hDepthLe_3, hLogLePow_4 := hLogEqBy_67,
      hPowLeAdjoinMembership := fun n _ => by
        rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9]
        exact ⟨(hPosIdentity_6 _ (hPowEqPowPos_3 c') hP1).trans (hAdjoinMembership_7 n), hExpIdentity_17.trans (hAdjoinMembership_7 n)⟩,
      depthLe_3 := hAddLeFoldl subalgebraMatrixOfReal (by omega) hP2, hPowBound_8 := by rw [hSubalgebraIdentity_9, hEqInProof_45]; exact hSubBound_2, hPrimeDiscrEqOne := hsplit,
      hSubalgebraBound := by rw [hSubalgebraIdentity_9]; exact hLogLePow_13, monotoneLe_2 := by rw [hToNatIdentity]; exact hKL, hExpLeMul := by rw [hEqInProof_45, hSubalgebraIdentity_9]; exact hVrEqExp,
      hMulLeExp_4 := by rw [hEqInProof_45]; exact ⟨vAdd_7, hOneBound_37⟩, valuationCondition_7 := fun Q hQ => (hQs Q hQ).1,
      hPowStrictBound := fun Q hQ => by rw [← hZImpl]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      hCardBound_9 := by rw [hSubalgebraIdentity_9]; exact hCardEqBy_30,
      hPowLeProd := by
        rw [hDepthLe_6, hHIdentity, hSubalgebraIdentity_9, pow_mul (T ^ hPowEqBy_3 * T) subalgebraMatrixOfReal]
        exact hCardNeZero _ (pow_nonneg (hPowEqPowPos_3 subalgebraMatrixOfReal) _) (pow_le_pow_left₀ (hPowEqPowPos_3 subalgebraMatrixOfReal) hP2 _),
      hCardBound_8 := by rw [hSubalgebraIdentity_9]; exact hCardEqBy_8,
      addBoundLeMul := by
        rw [hHIdentity]; exact (pow_le_pow_left₀ hu0.le hPowOneIdentity _).trans (hTleImpl _ _ (by omega)),
      coeffHeightLePow := by
        rw [hHIdentity, hEqInProof_45, hMvPolynomialIdentity_26]
        exact (matrixLePow_6 hu0.le hPowOneIdentity (by linarith only [hPowEqZpowNonneg_2]) hE0.le hIndepGt_2 hMatrixNonneg_5 hMatrixLeT hValueNonneg_25
          (hContinuousEqContinuousConst.trans hPowOneIdentity)).trans (hTleImpl _ KerIsOfFinAddOrderRangeKerData (by omega)),
      depth_le := by
        rw [hHIdentity, hEqInProof_45, hSubalgebraIdentity_9]
        exact powLeMul_6 (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [hMulIdentity_68, h]) hu0 (hLtOfLtOfLeIdentity hPowEqBy_3).le hE0.le hE2Impl (logNumberField_3 _ (by omega)),
      hExpLeMul_3 := by
        rw [hHIdentity, hEqInProof_45, hSubalgebraIdentity_9]
        exact NegLeNegIffLeInvMulIffTheory.cardBound_9 hPowIdentity_10 (hLtOfLtOfLeIdentity hPowEqBy_3).le hE0.le hE2Impl (logNumberField_3 _ (by omega)),
      hLe_28 := by rw [hSubalgebraIdentity_9]; exact sumCondition_5, hLe_30 := by rw [hPowEqBy_5], depthLe_2 := hPowIdentity_136,
      hPowBound_29 := by rw [hHIdentity, hMvPolynomialIdentity_26]; exact hdimLe.trans hPowIdentity_111,
      hPowBound_23 := by rw [hDepthLe_7]; exact inv_anti₀ (pow_pos (hLtOfLtOfLeIdentity SubgroupTopCondition_3) cH) hPowEqPowMul_6, hLe_29 := by rw [hHIdentity, hDepthLe_7],
      hPowBound_27 := by rw [hDepthLe_6, hHIdentity]; exact (hDepthLe_17 _ hPowEqPowPos_18 hdimLe).trans hDepthLe_3,
      hPowLeNatural := fun n _ => by rw [hDepthLe_6, hHIdentity]; exact (hPosIdentity_6 _ hPowEqPowPos_18 hdimLe).trans (hAdjoinMembership_7 n),
      hLogLeAdd := by rw [hEqInProof_45]; exact hDepthLe_15, realInProof_17 := by rw [hEqInProof_45]; exact hByIdentity_6,
      logBound_34 := by rw [hSubalgebraIdentity_9]; exact hLogBound_37, hLogBound_25 := by rw [hHIdentity, hSubalgebraIdentity_9]; exact hLogIdentity_32,
      hExpBound_2 := by rw [hEqInProof_45]; exact hExpIdentity_10,
      hMulLePow := hPowEqBy_85 }, hℓ.le⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
