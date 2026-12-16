module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraEqTop
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.UnfoldSubringIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

section ComputableFactorialCondition

variable {r : ℕ}

private theorem valueNonneg_241 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ toFunInvFun_3 a b j μ := le_max_left _ _

private theorem mulBoundInProof_150 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : toFunInvFun_3 a b j μ ≤ 3 * a * b j μ := by
  unfold toFunInvFun_3
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem maxMin_13 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have hlinImpl : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h1Impl⟩ | ⟨h1, h1Impl⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hlinImpl

private theorem addBound_353 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + toFunInvFun_3 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + toFunInvFun_3 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := maxMin_13 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ) * ρ| := le_abs_self _
      _ = |toFunInvFun_3 a b j' μ - toFunInvFun_3 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem matrixZModBound_3 (i : Fin (r + 1)) : |ProjectiveLineCones.matrixZMod r i| ≤ r / 2 := by
  unfold ProjectiveLineCones.matrixZMod
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end ComputableFactorialCondition

private theorem measurableCondition_4 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition m b) (hmn : m ≤ n) :
    ZeroFreeHalfPlane.MeasurableCondition n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem toNNRealMeasurable {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (hbSImpl : ZeroFreeHalfPlane.MeasurableCondition n b)
    (hcSImpl : ZeroFreeHalfPlane.MeasurableCondition n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    MeasurableConditionCondition n (indicatorMatrixZMod r a b c) := by
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, hba, hbz⟩ := hbSImpl
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, hca, hcz⟩ := hcSImpl
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (Bc + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := hbmImpl m
    have hc := hcmImpl m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold toFunInvFun_3
    fun_prop
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ Bc := by exact_mod_cast hBc m μ
      have hIfPosIdentity : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have hb0Impl : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := valueNonneg_241 a b m μ
      have hg := mulBoundInProof_150 ha b m μ
      have hρ := (abs_le.mp (matrixZModBound_3 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : toFunInvFun_3 a b m μ * ProjectiveLineCones.matrixZMod r i ≤ toFunInvFun_3 a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : toFunInvFun_3 a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * Bc := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left hIfPosIdentity (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [indicatorMatrixZMod, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hAddIdentity_91 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have hb0Impl : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := addBound_353 (r := r) ha b (hba m μ) (matrixZModBound_3 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have hb0Impl : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : toFunInvFun_3 a b m μ = 0 := by
      unfold toFunInvFun_3
      rw [hb0Impl]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [indicatorMatrixZMod, Set.indicator, Pi.zero_apply]
    rw [hg, hb0Impl, hc0]
    simp

theorem measurableConditionIdentity_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    (∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)) →
    (∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) → (∀ α j k, ¬ RampProfiles.ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0) →
    (∀ x : SubringOrderExponentTestData Φ β r, ZeroFreeHalfPlane.MeasurableCondition sc.n (SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18 x)) ∧
    (∀ α, MeasurableConditionCondition sc.n (indicatorMatrixZMod (artinLSeriesCutOutInWeight β r) (artinLSeriesCutOutInWeight_3 h) ((finiteIndexInProof_18 α).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η))) ∧
    (∀ α, MeasurableConditionCondition sc.n (fun l : Fin (artinLSeriesCutOutInWeight β r + 1) => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 (α, l)).of_applyInProof h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc finiteIndexInProof_18 hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have hok : ∀ α, (finiteIndexInProof_18 α).SubringLamCondition r k₀ (logInProof_13 η) := fun α =>
    unfoldSubringIdentity hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact CoeZeroMeasurableSetTheory.measurableCondition_2 (MatrixInProof.measurableConditionOfApply (hok x.1) h η) hrn _
  · have hc : MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η = (r : ℝ≥0) • (finiteIndexInProof_18 α).of_applyInProof h η := by
      funext j μ
      simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine toNNRealMeasurable (by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos])
      (measurableCondition_4 (MatrixInProof.measurableConditionOfApply (hok α) h η) hrn)
      (CoeZeroMeasurableSetTheory.measurableCondition_2 (MatrixInProof.measurableConditionOfApply (hok α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [MatrixInProof.of_applyInProof]
      split_ifs
      · exact (hok α).2.1 _ _
      · exact zero_le_one
    · simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact measurableCondition_4 (MatrixInProof.measurableConditionOfApply (submoduleMatrixLog hN (hok α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
