module
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtIccLog2
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableGtIccLog
public import P.GaloisPrimeEstimates.DepthMeasures.IccEqRange
public import P.GaloisPrimeEstimates.DepthMeasures.MeasurableGt
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.TowerConstants.PairIdentityEqZero
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.DepTauCardDepData ZeroFreeHalfPlane.IndicatorUnionOfDisjointIocTheory

theorem TendstoFinsetSumCondition.iEqJ_3 (g : TendstoFinsetSumCondition) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.tendstoGtElimDistinct i → μ ∈ g.tendstoGtElimDistinct j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem TendstoFinsetSumCondition.mulNonnegCastNonnegLt (g : TendstoFinsetSumCondition) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.hValuePos_2.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp h0)
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem TendstoFinsetSumCondition.expBound_71 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.hValuePos.le
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace TowerConstantsImpl
variable {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L)

theorem oneBound_216 (j d : ℕ) (μ : ℝ) : t.rangeCardBound j d μ ≤ 1 := by
  unfold TowerConstantsImpl.rangeCardBound
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hValuePos_29⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, hValuePos_29]
      · exact zero_le_one
    · intro b _ hNeInProof
      have hb : μ ∉ g.tendstoGtElimDistinct b := fun h => hNeInProof (g.iEqJ_3 h hValuePos_29)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem cardBoundBound_3 (i : ℕ) : t.cardBound_2 i ≤ t.n := by
  unfold TowerConstantsImpl.cardBound_2 TowerConstantsImpl.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem measurableCondition_27 (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : MeasurableCondition n (t.rangeCardBound j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.oneBound_216 j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstantsImpl.rangeCardBound
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.cardBound_2 i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold TowerConstantsImpl.rangeCardBound
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.cardBound_2 i
    · have h2 : d < t.cardBound_2 i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [TowerConstantsImpl.rangeCardBound, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.cardBound_2 i := by have := t.cardBoundBound_3 i; omega
    simp [this]

end TowerConstantsImpl

theorem mBound_5 {m : ℕ} (hm : 4 ≤ m) : memIcc (mGe m) ≤ m := by
  unfold memIcc mGe
  omega

theorem iccLogEqZero_5 {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (hWLeD : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : iccLog m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact iccLogEqZero hWLeD hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr hWLeD)
    have hw : (memIcc (mGe m) : ℝ) ≤ m := by exact_mod_cast mBound_5 hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have hltInProof_2 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hcongInProof_3 : (memIcc (mGe m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := iccLogEqZero_2 hμ0 hcongInProof_3
    have h1 := iccLogLeMul m k hWLeD hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (iccLogNonneg m k wd r μ i)

theorem measurableConditionGtIccLog_3 {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (hWLeD : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    MeasurableCondition (2 * m) fun i μ => (matrixEqCard A a (iccLog m k wd r μ i / logInProof_9 (mGe m))).toNNReal := by
  have mvPowerSeriesPderiv : 0 < logInProof_9 (mGe m) := SumIccSuccTopIntegralAddAdjacentTheory.logPos_11 (by unfold mGe; omega)
  apply measurableConditionGtToNNReal_4 (g := fun μ i => matrixEqCard A a (iccLog m k wd r μ i / logInProof_9 (mGe m))) (C := 1)
  · intro i
    exact measurableGt_12 A a ((measurableGtIccLog m k wd r i).div_const _)
  · intro i μ
    exact oneBound_47 A a _
  · intro μ i
    have h := antitoneIccLog m k wd r μ (Nat.le_succ i)
    have h' : iccLog m k wd r μ (i + 1) / logInProof_9 (mGe m) ≤
        iccLog m k wd r μ i / logInProof_9 (mGe m) := div_le_div_of_nonneg_right h mvPowerSeriesPderiv.le
    unfold matrixEqCard
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [iccLogEqZero_5 (by omega) hWLeD hr hk hi, zero_div, valueEqZero_98]

theorem measurableConditionGtToNNReal_3 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    MeasurableCondition 1 (digitsInProof fun μ => (matrixEqCard A α (φ μ)).toNNReal) :=
  measurableCondition (measurableGt_12 A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using oneBound_47 A α (φ μ)⟩

section MatrixAlgCondition
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end MatrixAlgCondition

end ZeroFreeHalfPlane
