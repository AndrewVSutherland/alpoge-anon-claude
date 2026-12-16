module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul
import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
import P.GaloisPrimeEstimates.WitnessContexts.LogBound
import P.GaloisPrimeEstimates.ScaleParameters.CardBound
import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
import P.GaloisPrimeEstimates.ScaleParameters.DistLeMul
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound
import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
import P.GaloisPrimeEstimates.ScaleParameters.TruncIdentity
import P.GaloisPrimeEstimates.ScaleParameters.LogBound2
import P.GaloisPrimeEstimates.ScaleParameters.DistLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem spanIdentity_67 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : Fin 2 → X) :
    boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold boxSum
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, boxEqTop]
  have hNeInProof : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [boxMidIdentityEq]

theorem PairMemDomUpperData.AtTopMeasureCondition.existsInvAnti (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.AtTopMeasureCondition sc q a) : ∃ J' : w.AtTopMeasureCondition sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem powLeLog_5 (cH cF m c : ℕ) (hMEqAdd : m = 20 * cF + 60)
    (hCEqAdd : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (hAddLeFoldl : ParWidthFactorialBoundTestData c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (finiteTypeEqSpec : TowerConstantsImpl g L) (iA tA : ℕ) (hK : g.K ≤ 2 * L)
    (expInProof_155 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (isIntegralInProof_182 : L ≤ iA) (hIABound : iA ≤ tA) (htA : tA ≤ g.K)
    (hft1Impl : ∀ i, iA ≤ i → i < tA → finiteTypeEqSpec.finiteTypeEqSpec i = 1) (hValueEqZero_30 : ∀ i, tA ≤ i → finiteTypeEqSpec.finiteTypeEqSpec i = 0) (hLe_91 : finiteTypeEqSpec.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : finiteTypeEqSpec.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (invAnti_2 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (hLogLeZ_2 : k * Real.log q₀ ≤ z) (hzT : z ≤ sc.T)
    (adjoinMembership powIdentityMembership : ℕ) [NeZero adjoinMembership] [NeZero powIdentityMembership] (hqA : adjoinMembership = (q₀ : ℕ) ^ (n' + b)) (coeffInProof_55 : powIdentityMembership = (q₀ : ℕ) ^ k)
    (prodMulDistribHprod : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ powIdentityMembership) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((powIdentityMembership : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log powIdentityMembership ≤ sc.T) ∧
    ((0 : ℝ) < powIdentityMembership) ∧
    ((powIdentityMembership : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ powIdentityMembership) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.ValFrameCondition ⌊sc.lo⌋₊ ζ) ∧
    (MeasurableCondition 1 (g.icoIndicator iA tA)) ∧
    (g.LamCondition (g.icoIndicator iA tA)) ∧
    (∀ m μ, g.icoIndicator iA tA m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((adjoinMembership : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ adjoinMembership) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with hTdef
  set submoduleGt_4 : ℝ := (T ^ m)⁻¹ with formHeightInProof_11
  set FrameAnalyticAtLawData : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with hCoeffEqBy
  have hMonoIdentity_3 := hAddLeFoldl
  obtain ⟨⟨he, hAlgebraMapIdentity_9⟩, hOneLeMul_2, expInProof_150, hPowBound_72, hPowEqBy_8, hCardEqMulLeMulLeft_2, hScInProof_29, consValFinOne, hOneIdentity_12⟩ := hMonoIdentity_3
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [hCEqAdd]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hLeTransIdentity_41 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have hLeTransIdentity_38 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (hLeTransIdentity_41 ha)
  have hmcImpl : m ≤ c := hLeTransIdentity_38 (by omega)
  have hMulEqMulLeMulLeft_2 : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (hLeTransIdentity_41 (by omega))
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have isometryInProof_8 : T ≤ g.β * T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hMulEqLeMulOfOneLeRight_4 : g.β ≤ g.β * T := le_mul_of_one_le_right filterInProof_54.le coefficientNormInProof
  have hMaxIdentity : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ coefficientNormInProof h
  have hMvPolynomialEqBy_4 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have hPowIdentity_125 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (hMaxIdentity h).trans hPowBound_72
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := sc.logLe_2
  have hLogEqLogBound_2 : Real.log sc.Y ≤ T := sc.logBound_47
  have hLogBound_52 : Real.log g.β ≤ T := logBound_96 hc1 hAddLeFoldl
  have he0 : 0 < sc.e := sc.valuePos
  have hGT : T ≤ sc.G := sc.maxBound
  have hm1 : 1 ≤ m := by omega
  have hMulEqDivLeIff : 60 ≤ m := by omega
  have isHomogeneousGt : 20 * cF + 60 ≤ m := by omega
  have hSubmoduleGtIdentity : 0 < submoduleGt_4 := by simp only [formHeightInProof_11]; positivity
  have hTm : T ≤ T ^ m := by simpa using hMaxIdentity hm1
  have hee : sc.e ≤ submoduleGt_4 := he.trans (by simp only [formHeightInProof_11]; exact inv_anti₀ (by positivity) (hMaxIdentity hmcImpl))
  have hLeMaxOfLeLeftIdentity : T ≤ FrameAnalyticAtLawData := le_max_of_le_left hGT
  have hTransIdentity : (1 : ℝ) ≤ FrameAnalyticAtLawData := le_trans coefficientNormInProof hLeMaxOfLeLeftIdentity
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := sc.logLe
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith
  have hLogBound_39 : (sc.n : ℝ) ≤ T := sc.logLe_3
  have hPowIdentity_122 : (powIdentityMembership : ℝ) = (q₀ : ℝ) ^ k := by rw [coeffInProof_55]; push_cast; ring
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hLogLeZ_3 : Real.log powIdentityMembership ≤ T := by
    rw [hPowIdentity_122, Real.log_pow]
    exact hLogLeZ_2.trans hzT
  have hInvAnti_2 : (0 : ℝ) < powIdentityMembership := by rw [hPowIdentity_122]; positivity
  have hExpEqBy_23 : (powIdentityMembership : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log hInvAnti_2]; exact Real.exp_le_exp.mpr hLogLeZ_3
  have hSqrtBound_2 : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ hHahnSeriesIdentity sc.nBound
  have hPowEqBy_101 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ powIdentityMembership := by
    intro a ha
    refine le_trans ?_ prodMulDistribHprod
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      hMvPolynomialEqBy_4 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul hSqrtBound_2 h1 (by positivity) (by positivity)
  have coefficientNormMvPolynomial : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hTBound_2 3
  have hbig : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C hjpImpl hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans coefficientNormMvPolynomial) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := hMaxIdentity hjpImpl
  have hXLePow_2 : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x hjpImpl hC hC0Impl hx0 hx
    have h1 := hbig hjpImpl hC
    have hPowEqPolynomial : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ hPowEqPolynomial.ne'
  have hTY : T ≤ sc.Y := isometryInProof_8.trans ((by simpa using hMvPolynomialEqBy_4 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (hPowEqBy_8.trans hLtOfMulLtMulLeft))
  have hLogEqLeLogIffExpLe : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le hT0Impl).mpr expInProof_150
  have hMulEqBy_7 : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (hLogEqLeLogIffExpLe.trans (Real.log_le_log hT0Impl hTY)) (by positivity)
      _ ≤ T := sc.hLogLeT
  have hMulEqLogLeSubOneOfPos : (g.K : ℝ) * g.η ≤ T := hLogEqLeLogIffExpLe.trans ((Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith only [hT0Impl]))
  have hPowEqBy_57 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (by positivity)
  have hPowEqPowLePowLeft_11 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ hT0Impl.le isometryInProof_8 m
  have hPowEqBy_78 : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hPowEqBy_57 cH
  have hPowEqBy_53 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [formHeightInProof_11, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have hMultOne : m + 22 ≤ c := hLeTransIdentity_38 (by omega)
  have hPowEqLeTrans_25 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ coefficientNormInProof
  have hPowEqBy_95 : (T ^ 22 * (FrameAnalyticAtLawData * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [hCoeffEqBy, max_eq_right h]
      have hPowEqPowLePowLeft_29 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ hT0Impl.le isometryInProof_8 22
      have hexpImpl : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := hLeTransIdentity_41 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := hMvPolynomialEqBy_4 hexpImpl
        _ ≤ sc.ω.Λ := hCardEqMulLeMulLeft_2
    · rw [hCoeffEqBy, max_eq_left h]
      have hG0Impl : 0 ≤ sc.G := by linarith only [hGT, coefficientNormInProof]
      have hEBound : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (hMaxIdentity hMultOne))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left hEBound hG0Impl
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.hPowBound
  have hPowEqBy_61 : (FrameAnalyticAtLawData * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ hPowEqBy_95
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hPowEqLeTrans_25) 20
  have hLogCard_2 : g.β⁻¹ ≤ (submoduleGt_4 / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := hPowIdentity_125 (hLeTransIdentity_38 (by omega))
    have hBijectiveKerEqSpanEq : (submoduleGt_4 / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [formHeightInProof_11]; field_simp; ring
    rw [hBijectiveKerEqSpanEq]; exact inv_anti₀ (by positivity) h
  have hPowEqBy_62 : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact hPowIdentity_125 hMulEqMulLeMulLeft_2
  have hPowIdentity_129 : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := hMvPolynomialEqBy_4 hMulEqMulLeMulLeft_2
  have hByIdentity_61 : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.ValFrameCondition ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(consValFinOne P hP).1, (consValFinOne P hP).2.trans ?_⟩
    gcongr
  have hMeasurableConditionEqBy : MeasurableCondition 1 (g.icoIndicator iA tA) := by
    rw [← g.leRflEqIcoIndicator htA]
    refine DepTauCardDepData.measurableConditionOfApply (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < tA then 1 else 0) ≤ 1
    split_ifs <;> simp
  have hIcoIndicatorIdentity : g.LamCondition (g.icoIndicator iA tA) := by rw [← g.leRflEqIcoIndicator htA]; exact DepTauCardDepData.ofApply_2 _
  have hAle : ∀ m μ, g.icoIndicator iA tA m μ ≤ 1 := by rw [← g.leRflEqIcoIndicator htA]; exact DepTauCardDepData.ofApplyLeOne _
  have hPowEqBy_83 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using hMvPolynomialEqBy_4 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [hTBound_2]) filterInProof_54.le
      _ ≤ (g.β * T) ^ c := h1
  have hPowEqBy_47 : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using hMaxIdentity hc1
    linarith only [h1, hTBound_2]
  have hPowEqBy_89 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left hPowEqBy_83 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := invAnti_2
  have hAdjoinMembershipEqPow : (adjoinMembership : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [hqA]; push_cast; ring
  have hAdjoinMembershipEqBy : 10 * g.β * sc.Y ≤ adjoinMembership := by
    rw [hAdjoinMembershipEqPow]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ hPowEqOneLePow_2
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := hPowEqBy_89
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * submoduleGt_4 with heImpl
  set G' : ℝ := 10 ^ 6 * T ^ 20 * FrameAnalyticAtLawData with hG'
  have hPowEqLeTrans_4 : T ≤ T ^ 20 := by simpa using hMaxIdentity (show 1 ≤ 20 by norm_num)
  have hPowEqBy_72 : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * FrameAnalyticAtLawData := by
      calc (1 : ℝ) ≤ FrameAnalyticAtLawData := hTransIdentity
        _ ≤ 10 ^ 6 * FrameAnalyticAtLawData := le_mul_of_one_le_left (by linarith only [hTransIdentity]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * FrameAnalyticAtLawData) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have hPowEqBy_49 : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := hMaxIdentity (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [hTBound_2]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have hSideEqBy : e' ≤ 1 / T ^ 20 := by
    rw [heImpl, formHeightInProof_11, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hPowEqBy_49]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := hPowIdentity_125 (hLeTransIdentity_38 (by omega))
    have h4 : (submoduleGt_4 / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [formHeightInProof_11]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (submoduleGt_4 / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [heImpl]; linarith only [hSubmoduleGtIdentity]
  have hValueNonneg_27 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ hPowEqBy_95
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', heImpl, formHeightInProof_11, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [hTBound_2]
    calc 10 ^ 6 * T ^ 20 * FrameAnalyticAtLawData ≤ 120 * T ^ 2 * T ^ 20 * FrameAnalyticAtLawData := by gcongr
      _ = T ^ 22 * (FrameAnalyticAtLawData * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨hTBound_2, coefficientNormInProof, hT0Impl, filterInProof_54, hce, hc1, hLeTransIdentity_41, hLeTransIdentity_38, hmcImpl, hMulEqMulLeMulLeft_2, hAddBound_15, hX1, isometryInProof_8, hMulEqLeMulOfOneLeRight_4, hMaxIdentity, hMvPolynomialEqBy_4, hPowIdentity_125, hLtOfMulLtMulLeft,
    hLogEqLogBound_2, hLogBound_52, he0, hGT, hm1, hMulEqDivLeIff, isHomogeneousGt, hSubmoduleGtIdentity, hTm, hee, hLeMaxOfLeLeftIdentity, hTransIdentity, hPowEqPowLtOne, hHahnSeriesIdentity, hLogBound_39, hPowIdentity_122, hPowEqOneLePow_2, hLogLeZ_3, hInvAnti_2,
    hExpEqBy_23, hSqrtBound_2, hPowEqBy_101, coefficientNormMvPolynomial, hbig, hXLePow_2, hTY, hLogEqLeLogIffExpLe, hMulEqBy_7, hMulEqLogLeSubOneOfPos, hPowEqBy_57, hPowEqPowLePowLeft_11, hPowEqBy_78, hPowEqBy_53, hMultOne, hPowEqLeTrans_25, hPowEqBy_95,
    hPowEqBy_61, hLogCard_2, hPowEqBy_62, hPowIdentity_129, hByIdentity_61, hMeasurableConditionEqBy, hIcoIndicatorIdentity, hAle, hPowEqBy_83, hPowEqBy_47, hPowEqBy_89, hAdjoinMembershipEqPow, hAdjoinMembershipEqBy, hPowEqLeTrans_4, hPowEqBy_72,
    hPowEqBy_49, hSideEqBy, hτ', hValueNonneg_27⟩

end ZeroFreeHalfPlane
