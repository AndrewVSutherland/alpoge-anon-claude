module
public import P.GaloisPrimeEstimates.TowerConstants.PowBound2
public import P.GaloisPrimeEstimates.TowerConstants.ExpCondition
public import P.GaloisPrimeEstimates.TowerConstants.ExpBound4
public import P.GaloisPrimeEstimates.TowerConstants.RangeLePow
public import P.GaloisPrimeEstimates.TowerConstants.ToFunElim2
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.TowerConstants.CardBound
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MGeRevPermApplyTheory
open ZeroFreeHalfPlane.DepTauCardDepData

section ConeClosedBallCondition
variable {w : PairMemDomUpperData} {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem measurableCondition_12 {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (hSubMemIdeal_2 : ∀ μ, γ μ ≤ 1) : MeasurableCondition n (digitsInProof γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold digitsInProof
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold digitsInProof
    split_ifs
    · exact hSubMemIdeal_2 μ
    · exact zero_le_one
  · simp [digitsInProof]
  · unfold digitsInProof
    split_ifs with h0
    · omega
    · rfl

theorem primesGt_2 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) i => digitsInProof (f i)) := by
  refine ⟨fun P _ => ⟨fun i => measurableCondition_12 hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : digitsInProof (f i) d μ ≤ 1 := by
    unfold digitsInProof
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem measurableGtToNNReal (g : TendstoFinsetSumCondition) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (matrixEqCard A α (logExp g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (matrixEqCard A α) := by
    unfold matrixEqCard
    fun_prop
  exact (hc.measurable.comp (measurableLogExp g L m ℓ wd)).real_toNNReal

theorem toNNRealLeOne (A α : ℕ) (x : ℝ) : (matrixEqCard A α x).toNNReal ≤ 1 := by
  have : matrixEqCard A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem oneBound_48 {γ : ℝ → ℝ≥0} (hSubMemIdeal_2 : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (digitsInProof γ d μ : ℝ) ≤ 1 := by
  have : digitsInProof γ d μ ≤ 1 := by
    unfold digitsInProof
    split_ifs
    · exact hSubMemIdeal_2 μ
    · exact zero_le_one
  exact_mod_cast this

theorem expNonneg_4 {g : TendstoFinsetSumCondition} {L m : ℕ} {wd : ℝ} (hm2Impl : 2 ≤ (m : ℝ)) (hj : 0 < g.expInProof_8 L)
    (hJLeM : g.expInProof_8 L ≤ (m : ℝ) * wd) :
    0 ≤ logExp_2 g L m ((m : ℝ) * wd) ∧
    g.expInProof_8 L / 2 * Real.exp (((logExp_2 g L m ((m : ℝ) * wd) : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have hLeMulOfOneLeRight : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have hLeAddOfNonnegLeftIdentity : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (hm2Impl.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.expInProof_8 L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.expInProof_8 L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have differentiableOnEqExp : 0 ≤ Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) := Real.log_nonneg hx1
  have edgeInProof_7 : logExp_2 g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [edgeInProof_7]
    exact Int.floor_nonneg.mpr (div_nonneg differentiableOnEqExp hLeMulOfOneLeRight.le)
  · have hfl : ((logExp_2 g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) := by
      rw [edgeInProof_7]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ hLeMulOfOneLeRight] at this
    have hbrImpl : (icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold icc_2
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le hLeMulOfOneLeRight.le
      rw [add_mul, div_mul_cancel₀ _ hLeMulOfOneLeRight.ne'] at h2
      linarith
    have hsum : (((logExp_2 g L m ((m : ℝ) * wd) : ℤ) : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.expInProof_8 L / 2 * Real.exp ((((logExp_2 g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.expInProof_8 L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem integralLeMul {g : TendstoFinsetSumCondition} {L m h : ℕ} {ℓ wd : ℝ} {iA tA : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (hWLeD : 0 < wd) (hj : 0 < g.expInProof_8 L) (hE : ExpCondition_4 g L m h ℓ wd iA tA) :
    ∫ μ, logExp g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, logExp g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.expInProof_8 L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [logExpEqZero_2 hm hℓ hWLeD h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have h1Impl : g.expInProof_8 L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (logExpNonneg hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, logExp g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (logExpNonneg hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem primesGtToNNReal (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : LogCondition κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (hLe_90 : 10 ≤ κ₃) (hLe_121 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, MGeLogTopLeData κ₃ ω g L m h k Y ℓ S G wd → LogCondition κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.expInProof_8 L / 2 * Real.exp (((j₂ : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun μ =>
          (matrixEqCard (2 ^ h) α (logInProof_12 ((fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.expInProof_8 L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logInProof_12 ((fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.expInProof_8 L / 2) j₁ j₂ μ) +
          g.expInProof_8 L / 2 * Real.exp (((j₂ : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => digitsInProof fun ν =>
              (matrixEqCard (2 ^ h) (2 ^ h - 1 - ((hEquiv x).1 : ℕ)) (logExp g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := isLtInProof_6.powBoundAlgebraMap
  have hHmeas_2 := isLtInProof_6.hLe_18
  have realInProof_44 : (10 : ℝ) ^ 6 ≤ m := isLtInProof_6.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) realInProof_44
  have hMaxIdentity_6 : (2 : ℝ) ≤ m := le_trans (by norm_num) realInProof_44
  have hm2Impl : 2 ≤ m := by exact_mod_cast hMaxIdentity_6
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hLogEqLeTrans : (1 : ℝ) ≤ ℓ := by linarith [isLtInProof_6.hLe_8]
  have hPowEqLeTrans_8 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hMem_24 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ hPowEqLeTrans_8 (by omega)) isLtInProof_6.hPowLeM
  have hValuationIdentity_2 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) isLtInProof_6.hPowLeS
  have hPowIdentity_143 : S ^ 10 ≤ wd := powLeWd isLtInProof_6
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) hPowIdentity_143
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := isLtInProof_6.powBoundInProof_5
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hIntegrableGtMul_2 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have hZModDistinct_2 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have hHAIdentity : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have hCardEqBy_48 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have hSumMemRange : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := isLtInProof_6.hLogLePow P hP
    have hAlgebraMapNeZero : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have hHmeas : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans hHmeas) hAlgebraMapNeZero (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hValuationIdentity_2
  have hj : 0 < g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
    exact mul_pos g.hValuePos (Real.exp_pos _)
  have hJLeM : g.expInProof_8 L ≤ (m : ℝ) * wd := by
    calc g.expInProof_8 L ≤ g.expInProof_8 L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := isLtInProof_6.hLe_7
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWdPos.le hm1
  obtain ⟨hj₂, hexpImpl⟩ := expNonneg_4 hMaxIdentity_6 hj hJLeM
  have hMLtA : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have hExpEqBy_17 := hexpImpl.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logExp_2 g L m ((m : ℝ) * wd)) (isLtInProof_6.mono hLe_90 hLe_121)
    (logCondition isLtInProof_6 hLe_121 (logCondition_7 isLtInProof_6 hq)) le_rfl hj₂ hExpEqBy_17
  have hint := integralLeMul hm2Impl hLogEqLeTrans hWdPos hj hE
  have hIntegrableOnConstIdentity : 0 ≤ ∫ μ, logExp g L m ℓ wd μ :=
    integral_nonneg fun μ => (logExpNonneg hm2Impl hLogEqLeTrans μ).1
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLqNonneg : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have hpowImpl : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hPowEqLeTrans_8 hLe_121
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hPowEqLeTrans_8 (by omega)
  have hM0Impl : 0 ≤ (m : ℝ) * wd := by positivity
  have hE0 : 0 ≤ g.expInProof_8 L / 2 * Real.exp (((logExp_2 g L m ((m : ℝ) * wd) : ℝ) +
      icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have hmainImpl : Real.log q * (∫ μ, logExp g L m ℓ wd μ) +
      g.expInProof_8 L / 2 * Real.exp (((logExp_2 g L m ((m : ℝ) * wd) : ℝ) +
        icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, logExp g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint hIntegrableOnConstIdentity (by positivity)
    have h2 := mul_le_mul hexpImpl hpowImpl (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have frameInProof_3 := mul_le_mul_of_nonneg_left hmainImpl (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have hPowIdentity_48 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) hValuationIdentity_2)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) hPowIdentity_143)
  have hOneLeWd : 1 ≤ wd := le_trans (one_le_pow₀ hm1) hPowIdentity_48
  have hSubringGtMvPolynomial : (200 * ℓ) ^ κ ≤ m := isLtInProof_6.hPowLeM
  have hPowEqBy_94 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := hPowIdentity_48.trans (le_self_pow₀ hOneLeWd (by norm_num))
    have h8Impl : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul hIntegrableGtMul_2 (mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := isLtInProof_6.hPowLeG_2
  have hReindexEqIsLocalRing : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) hPowEqBy_94
  have hmeas : ∀ α : ℕ, Measurable fun ν => (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd ν)).toNNReal :=
    fun α => measurableGtToNNReal g L m (2 ^ h) α ℓ wd
  have hle1 : ∀ (α : ℕ) μ, (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => toNNRealLeOne _ _ _
  have H2 : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' H1 frameInProof_3 le_rfl
  have hPrimesGt : MeasurableConditionCardCondition ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd ν)).toNNReal) :=
    primesGt_2 le_rfl (fun α => hmeas α) (fun α => hle1 α) hS1 hHAIdentity (hSumMemRange 1 (by omega))
  have H3Impl : w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => PairMemDomUpperData.FamilyCondition.totalDegreeInProof (by omega) hPrimesGt (H2 X hX)
  have hCardEqBy_10 : MeasurableConditionCardCondition ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) α (logExp g L m ℓ wd ν)).toNNReal) :=
    primesGt_2 (by omega) (fun α => hmeas α) (fun α => hle1 α) hS1 hHAIdentity (hSumMemRange (2 * m) le_rfl)
  have CharZeroIsAlgClosedCondition_2 : w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine PiCongrLeftSymmApplyPiCongrLeftTheory.hXSubmoduleIndep Fin.revPerm (fun _ => rfl) hCardEqBy_10 (fun P _ α => ?_) H3Impl
    have hα := α.isLt
    have hAevalIdentity_8 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [hAevalIdentity_8]
  have PolynomialIsAlgebraicCondition := PairMemDomUpperData.SrcCompatAevalIffTgtData.inlMemInr (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hReindexEqIsLocalRing)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact hPowEqBy_94)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => measurableCondition_12 (by omega) (hmeas _) (hle1 _))
    (fun _ P α d μ => oneBound_48 (hle1 _) d μ)
    (powLeQ isLtInProof_6 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => CharZeroIsAlgClosedCondition_2)
  have hPrimesGt_2 : MeasurableConditionCardCondition ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (logExp g L m ℓ wd ν)).toNNReal) :=
    primesGt_2 (by omega) (fun y => hmeas _) (fun y => hle1 _) hS1 hCardEqBy_48 (hSumMemRange (2 * m) le_rfl)
  have CharZeroIsAlgClosedCondition_6 := PiCongrLeftSymmApplyPiCongrLeftTheory.hXSubmoduleIndep hEquiv.symm (q := fun _ => q) (fun _ => rfl) hPrimesGt_2
    (a' := fun (_ : Nat.Primes) (x : σ) => digitsInProof fun ν =>
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - ((hEquiv x).1 : ℕ)) (logExp g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) PolynomialIsAlgebraicCondition
  refine PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' CharZeroIsAlgClosedCondition_6 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end ConeClosedBallCondition

end MGeRevPermApplyTheory
end ZeroFreeHalfPlane
