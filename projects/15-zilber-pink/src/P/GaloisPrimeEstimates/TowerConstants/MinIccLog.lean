module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.GaloisPrimeEstimates.TowerConstants.ExpCondition
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableConditionGtToNNReal
public import P.GaloisPrimeEstimates.ExponentialGrids.MeasurableIcoIndicator
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane

open ZeroFreeHalfPlane.DepTauCardDepData ZeroFreeHalfPlane.IndicatorUnionOfDisjointIocTheory

def minIccLog {g : TendstoFinsetSumCondition} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (realInProof_137 : ℝ → ℝ) (t : TowerConstantsImpl g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((matrixEqCard A a (iccLog m k wd r μ d / logInProof_9 (mGe m))).toNNReal +
    digitsInProof (fun ν => (matrixEqCard A (A - 1 - α) (realInProof_137 ν)).toNNReal) d μ + t.rangeCardBound L d μ)

theorem measurableLogExp (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) : Measurable (logExp g L m ℓ wd) :=
  measurableInProof_3 _ _ _ _ _ _

theorem ioiInProof_3 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ContDiffTsupportCondition (1 / 20) (ioiInProof_2 (200 * ℓ) (1 / 20)) :=
  unfoldCeilPosGt (by norm_num) (by norm_num) (by linarith)

theorem powPos_16 {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpowImpl : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hpowImpl

theorem logExpNonneg {g : TendstoFinsetSumCondition} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ logExp g L m ℓ wd μ ∧ logExp g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := powPos_16 hm
  unfold logExp logExp_3 logInProof_12
  split_ifs
  · exact Set.mem_Icc.mp (iccMembership (ioiInProof_3 hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem logExpEqZero_2 {g : TendstoFinsetSumCondition} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (hWLeD : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : logExp g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := powPos_16 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 hWLeD
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.expInProof_8 L / 2 := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
    have := g.hValuePos
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hPowIdentity_33 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have hMatrixBound : Real.log (μ / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have differentiableOnEqExp : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have hl2Impl := Real.log_two_gt_d9
  have hprodImpl := mul_lt_mul_of_pos_right (lt_trans hl2Impl differentiableOnEqExp) hP
  have hρ : (icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold icc_2
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold logExp logExp_3 logInProof_12 logExp_2
  rw [if_pos hμ0]
  refine valueEqZero_143 (ioiInProof_3 hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have ht2Impl := (Set.mem_Ico.mp ht).2
  have hfl : ((icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, hMatrixBound]
    push_cast
    linarith
  have haddImpl := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at haddImpl
  omega

theorem MGeLogTopLeData.logBound_145 {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.expInProof_8 L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.hLe_8
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.hPowLeS
  have hVrEqExp : 1 ≤ g.expInProof_11 L := by
    unfold TendstoFinsetSumCondition.expInProof_11
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hVrEqExp)) hR.hExpBound
  have hj : 1 ≤ g.expInProof_8 L := one_le_mul_of_one_le_of_one_le hβ hVrEqExp
  have hWLeD : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.hLe_7
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) hWLeD
  have hMLtA : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.expInProof_8 L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) hMLtA)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.hPowLeG_2) hR.hLogBound_10
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.hLe_18; omega)) hR.hPowLeM
  linarith

theorem measurableConditionGtMin_5 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b)
    (hc : MeasurableCondition n c) : MeasurableCondition n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem oneBound_63 (m A k : ℕ) (wd r : ℝ) (realInProof_137 : ℝ → ℝ) (t : TowerConstantsImpl g L) (α a d : ℕ) (μ : ℝ) :
    minIccLog m A k wd r realInProof_137 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem measurableConditionLogExp (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    MeasurableCondition (2 * m) (minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a) := by
  have hr := hT.submoduleIffSub α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := measurableConditionGtIccLog_3 hT.m_ge hT.valuePos_10 hr0 hT.k_pos (2 ^ h) a
  have h2' := measurableConditionGtToNNReal_3 (2 ^ h) (2 ^ h - 1 - α) (measurableLogExp g L m ℓ wd)
  have h2 : MeasurableCondition (2 * m)
      (digitsInProof fun μ => (matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (towerConstants_2 hT α a α.isLt).n ≤ 2 * m := by
    rw [towerConstantsIdentity hT α.isLt a]
    exact mulBoundInProof_17 hT a a.isLt
  have h3 := TowerConstantsImpl.measurableCondition_27 (t := towerConstants_2 hT α a α.isLt) L hn
  exact measurableConditionGtMin_5 h1 h2 h3

theorem logExpEqZero (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.submoduleIffSub α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hWLeD := hT.valuePos_10
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hm2Impl : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.hValuePos
  have hVrEqExp := hR.hPowLeExp
  have hj : g.expInProof_8 L = g.β * g.expInProof_11 L := rfl
  have hjposImpl : 0 < g.expInProof_8 L := by
    rw [hj]
    unfold TendstoFinsetSumCondition.expInProof_11
    positivity
  have hExpEqZeroLe : g.expInProof_8 L ≤ wd :=
    le_trans (le_mul_of_one_le_right hjposImpl.le (one_le_pow₀ hm1)) hR.hLe_7
  have hPowEqLeMulOfOneLeLeft_4 : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hWLeD.le hm2Impl
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) hWLeD.le)
    nlinarith
  have hX : iccLog m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply iccLogEqZero hWLeD hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left hm2Impl (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.expInProof_11 L := mul_le_mul_of_nonneg_left hVrEqExp hβ.le
          _ ≤ wd := hj ▸ hExpEqZeroLe
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have e3Impl := mul_le_mul_of_nonneg_right hr.1 hWLeD.le
      have e4 : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := iccLogLeMul m k hWLeD hr0 μ d
      have hw : (memIcc (mGe m) : ℝ) ≤ m := by
        exact_mod_cast mBound_5 (by have := hT.m_ge; omega)
      rw [iccLogEqZero_3 ?_ d] at h0
      · exact le_antisymm h0 (iccLogNonneg _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 hWLeD)]
        have : (memIcc (mGe m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 hWLeD.le) (by positivity) (by positivity)
        nlinarith
  have hY : digitsInProof (fun ν => (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : logExp g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.expInProof_11 L := le_trans (by nlinarith) hVrEqExp
        rw [hj]
        nlinarith
      · exact logExpEqZero_2 (by have := hT.m_ge; omega) (by linarith [hR.hLe_8]) hWLeD (by linarith)
    simp only [digitsInProof]
    split_ifs <;> simp [hφ, valueEqZero_98]
  have hZImpl : (towerConstants_2 hT α a α.isLt).rangeCardBound L d μ = 0 := by
    unfold TowerConstantsImpl.rangeCardBound
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.mulNonnegCastNonnegLt hmem) (not_lt.mpr hμ)
      · have h1 := g.expBound_71 (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.expInProof_8 L := rfl
        linarith
    · rfl
  unfold minIccLog
  rw [hX, hY, hZImpl]
  simp [valueEqZero_98]

end

end ZeroFreeHalfPlane
