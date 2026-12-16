module

public import P.ResidueBoxFamilies.CoefficientNets.FamMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powBoundInProof_1161 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem primeLeExp {T η ε : ℝ} {kl hMap : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (existsCongr : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) (existsDenCast : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hSubMemPow : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have hLogIdentity_71 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hSubMemPow
  have h1 : (hMap : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg hLogIdentity_3 hη.le)
    rw [← hLogIdentity_7] at hc
    calc (hMap : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg hLogIdentity_71 hη.le)
    rw [← existsDenCast] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + hMap : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have hWithZeroIdentity_2 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hEvalDistinct_3 : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have hOrderBound : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h10Impl : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, hEvalDistinct_3, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hOneDivIdentity_3 := inv_pos.2 hε
  calc Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem powBoundInProof_1334 {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : ParWidthFactorialBoundTestData c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, hCStrictBound, -, -, -, -, -⟩ := id hW
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc)), hτ⟩, SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hc⟩,
    (pow_le_pow_right₀ logInProof_149 hc).trans hG⟩

theorem existsLogNeZero_3 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ mvPolynomialBound : ℕ, ∀ c : ℕ, mvPolynomialBound ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl hMap m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + hMap ≤ g.K →
      hMap = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, ZeroFreeHalfPlane.MeasurableCondition m a → g.LamCondition a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i) →
      ∃ ζ : NeZeroFamZModCellData w sc q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hH
  refine ⟨mvPolynomialBound, fun c hc w sc g hR hG ε i₀ kl hMap m hε hε' hη hMulEqLog_4 hLogEqMulNonneg_11 hK hLogIdentity_7 existsDenCast hm q _ hq hlq a ha ha1Impl hdiscInProof_2 hIcoInclusion =>
    ?_⟩
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  obtain ⟨hR', hG'⟩ := powBoundInProof_1334 hR hG hc
  obtain ⟨q₀, hq₀, hPowEqOneLePow_50, hexpImpl⟩ := primeLeExp sc.tEqLeSelfPowLe g.hValuePos_2 hη hε hε' hLogIdentity_7 existsDenCast
  have hLK : i₀ - kl + (kl + hMap) = i₀ + hMap := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (hPowEqOneLePow_50.trans hMulEqLog_4) (i₀ - kl) (kl + hMap) (by omega) hexpImpl a m hm ha hdiscInProof_2 ha1Impl
    (by rw [hLK]; exact hIcoInclusion) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ mvPolynomialBound ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPowEqOneLePow_50 m) (pow_le_pow_right₀ coefficientNormInProof hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem logLePow_86 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, ZeroFreeHalfPlane.MeasurableCondition m b → g.LamCondition b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AtTopMeasureCondition sc Q b) := by
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ prodMulDistribHprod m hm b hb hdiscInProof_2 hb1 Q _ hPosOfNeZeroIdentity hLogIdentity_16 => ?_⟩
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  obtain ⟨-, -, hCStrictBound, -, -, -, -, -⟩ := id hW
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hW' : SubringOrderExponentTestData cF sc g sc.T := SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ logInProof_149 hc).trans hG
  obtain ⟨hb0Impl, hStepEqLeISup, hPlace_3, hbnImpl⟩ := id hb
  have hMeasurableConditionIdentity_19 : ZeroFreeHalfPlane.MeasurableCondition sc.n b := ⟨hb0Impl, hStepEqLeISup, hPlace_3, fun j hj => hbnImpl j (hm.trans hj)⟩
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P hP).2
  have hCardEqHY : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := prodMulDistribHprod
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 hPosOfNeZeroIdentity
      _ = Q := Real.exp_log hAevalGtElim
  have hLogLePow_12 : Real.log Q ≤ sc.T := by
    refine hLogIdentity_16.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q hMeasurableConditionIdentity_19 hdiscInProof_2 hb1 hCardEqHY hLogLePow_12

def NumberFieldFinrankCondition_9 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (i₀ kl hMap m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, ZeroFreeHalfPlane.MeasurableCondition m a → g.LamCondition a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.AtTopMeasureCondition sc Q a)) ∧ ∃ ζ : NeZeroFamZModCellData w sc q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ

theorem existsLogNeZero (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g → SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (Θ ε : ℝ) (i₀ kl hMap m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + hMap ≤ g.K → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q := by
  obtain ⟨mvPolynomialBound, hC⟩ := existsLogNeZero_3 hH
  refine ⟨mvPolynomialBound, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := logLePow_86 hH ce
  refine ⟨max (max mvPolynomialBound cF) 4000, fun c hc w sc g hR hW hG he hByIdentity Θ ε i₀ kl hMap m hΘ hPowBound_3 logInProof_151 hε hε' hLe_78 hη hLogEqMulNonneg_11 hK
    hLogIdentity_7 existsDenCast hm q _ hq hlq => ?_⟩
  intro b hb hdiscInProof_2 hb1 hIcoInclusion
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc4Impl : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  obtain ⟨-, -, hCStrictBound, hlo, -, -, -, -⟩ := id hW
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hCStrictBound
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := ((sc.existsComputableEffectiveCase P hP).1).trans (sc.existsComputableEffectiveCase P hP).2
  have hHahnSeriesIdentity : 1 ≤ sc.Y := ((one_le_pow₀ logInProof_149).trans hlo).trans hLtOfMulLtMulLeft
  have hY0Impl : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.nBound
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := powBoundInProof_1161 (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) hPowBound_3 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hSqrtBound_2 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos hY0Impl _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 logInProof_151
  have prodMulDistribHprod : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans hLtOfMulLtMulLeft).trans (le_self_pow₀ hHahnSeriesIdentity (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul hSqrtBound_2 (h1.trans hSqrtBound_2) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have hMulEqLog_4 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have conjInProof : (g.β * sc.T) ^ mvPolynomialBound ≤ sc.G := (pow_le_pow_right₀ logInProof_149 hcCImpl).trans hG
  have hqCImpl : (10 / ε) ^ m * sc.T ^ mvPolynomialBound ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof hcCImpl) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 prodMulDistribHprod m hm b hb hdiscInProof_2 hb1,
    hC mvPolynomialBound le_rfl w sc g hR conjInProof ε i₀ kl hMap m hε hε' hη hMulEqLog_4 hLogEqMulNonneg_11 hK hLogIdentity_7 existsDenCast hm q hqCImpl hlq b hb hdiscInProof_2 hb1 hIcoInclusion⟩

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
