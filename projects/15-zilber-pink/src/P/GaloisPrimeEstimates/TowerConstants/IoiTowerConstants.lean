module
public import P.GaloisPrimeEstimates.TowerConstants.LogExpLeExp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

open ZeroFreeHalfPlane.DepTauCardDepData MeasureTheory

private def rangeFilter_31 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < rangeFilter_7 B c y then 1 else 0

private def iocIndicator (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (rangeFilter_31 B (logInProof_32 B A a) d (μ / w) - rangeFilter_31 B (logInProof_32 B A (a + 1)) d (μ / w)) / μ

private def expInProof_81 (g : TendstoFinsetSumCondition) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  rangeFilter_31 B (logInProof_32 B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    rangeFilter_31 B (logInProof_32 B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def icoIndicator_4 (g : TendstoFinsetSumCondition) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.tendstoGtElimDistinct i).indicator (fun x => expInProof_81 g B A w a d i / x) μ

private theorem antitoneGt_5 (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => rangeFilter_7 B c μ := by
  intro μ μ' h
  unfold rangeFilter_7
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (antitoneGtIccLog B i h)⟩

private theorem measurableGt_13 (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => rangeFilter_31 B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => rangeFilter_7 B c (μ / w) :=
    fun x y hxy => antitoneGt_5 B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold rangeFilter_31
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem valueNonneg_243 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ rangeFilter_31 B c d y ∧ rangeFilter_31 B c d y ≤ 1 := by
  unfold rangeFilter_31
  split_ifs <;> norm_num

private theorem icoBound (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, rangeFilter_31 B c d y ≤ rangeFilter_7 B c y := by
  unfold rangeFilter_31
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < rangeFilter_7 B c y) ⊆ Finset.range (rangeFilter_7 B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrableIocIndicator {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (iocIndicator B A j u w a d) := by
  unfold iocIndicator
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (rangeFilter_31 B (logInProof_32 B A a) d (μ / w) - rangeFilter_31 B (logInProof_32 B A (a + 1)) d (μ / w)) / μ :=
    ((measurableGt_13 B _ d hw).sub (measurableGt_13 B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := valueNonneg_243 B (logInProof_32 B A a) d (μ / w)
    have h2 := valueNonneg_243 B (logInProof_32 B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |rangeFilter_31 B (logInProof_32 B A a) d (μ / w) - rangeFilter_31 B (logInProof_32 B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem expPos_11 (g : TendstoFinsetSumCondition) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.hValuePos (Real.exp_pos _)

private theorem integrableOnGtMin (g : TendstoFinsetSumCondition) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.tendstoGtElimDistinct i) := by
  have hp := expPos_11 g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurableSetInProof_13 (g : TendstoFinsetSumCondition) (i : ℕ) : MeasurableSet (g.tendstoGtElimDistinct i) := measurableSet_Ioc

private theorem integrableGtIndicator_2 (g : TendstoFinsetSumCondition) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.tendstoGtElimDistinct i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurableSetInProof_13 g i)).2 (integrableOnGtMin g i c)

private theorem integrableIcoIndicator (g : TendstoFinsetSumCondition) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (icoIndicator_4 g B A w L I a d) := by
  unfold icoIndicator_4
  exact integrable_finsetSum _ fun i _ => integrableGtIndicator_2 g i _

private theorem iocEqExp (g : TendstoFinsetSumCondition) (i : ℕ) (c : ℝ) :
    ∫ x in g.tendstoGtElimDistinct i, c / x = c * g.η := by
  have hp := expPos_11 g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.hValuePos (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.hValuePos_2])) g.hValuePos.le
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.hValuePos.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem ioiEqIco (g : TendstoFinsetSumCondition) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), icoIndicator_4 g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, expInProof_81 g B A w a d i * g.η := by
  unfold icoIndicator_4
  rw [integral_finsetSum _ fun i _ => (integrableGtIndicator_2 g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.tendstoGtElimDistinct i ⊆ Set.Ioi 0 := fun x hx => lt_trans (expPos_11 g i) hx.1
  rw [setIntegral_indicator (measurableSetInProof_13 g i), Set.inter_eq_right.2 hsub, iocEqExp]

private theorem icoEqExp_3 (g : TendstoFinsetSumCondition) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (coeFinsetProd_2 : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, expInProof_81 g B A w a d i =
      rangeFilter_31 B (logInProof_32 B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        rangeFilter_31 B (logInProof_32 B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, coeFinsetProd_2 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold expInProof_81
    push_cast
    ring

private theorem icoLeAdd (g : TendstoFinsetSumCondition) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (coeFinsetProd_2 : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, expInProof_81 g B A w a d i ≤ (memIcc B : ℝ) / 8 + 3 := by
  simp_rw [icoEqExp_3 g B A w a _ coeFinsetProd_2]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (expPos_11 g L) hw
  have hc : 0 ≤ logInProof_32 B A (a + 1) := by
    unfold logInProof_32 logInProof_9
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold memIcc; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, rangeFilter_31 B (logInProof_32 B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(valueNonneg_243 B (logInProof_32 B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ rangeFilter_7 B (logInProof_32 B A (a + 1)) y := icoBound _ _ _ _
    _ ≤ existsLogCard B (logInProof_32 B A (a + 1)) y := by
        unfold existsLogCard
        exact_mod_cast le_max_right _ _
    _ ≤ _ := factorialBound_2 hc hy

private theorem rangeLeLog_10 {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (hjuImpl : j ≤ u) (hw : 0 < w)
    (hLe_96 : memIcc B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), iocIndicator B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrableIocIndicator (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), iocIndicator B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, iocIndicator B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj hjuImpl
  have hbdImpl : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 hbdImpl).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [iocIndicator, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have hSeqEqRange : ∀ d, ∑ a ∈ Finset.range A, (rangeFilter_31 B (logInProof_32 B A a) d (μ / w) -
              rangeFilter_31 B (logInProof_32 B A (a + 1)) d (μ / w)) =
              rangeFilter_31 B (logInProof_32 B A 0) d (μ / w) - rangeFilter_31 B (logInProof_32 B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => rangeFilter_31 B (logInProof_32 B A a) d (μ / w)) A
          simp_rw [hSeqEqRange]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, rangeFilter_31 B (logInProof_32 B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(valueNonneg_243 B (logInProof_32 B A A) d (μ / w)).1]
            _ ≤ rangeFilter_7 B (logInProof_32 B A 0) (μ / w) := icoBound _ _ _ _
            _ ≤ (memIcc B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast hLe_96
        · simp [iocIndicator, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le hjuImpl]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

def ioiTowerConstants (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ : ℝ) -
      ((towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) d μ : ℝ)) ^ 2 / μ

private theorem ioiBound_4 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    ioiTowerConstants hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), iocIndicator (mGe m) (2 ^ h) (g.expInProof_8 L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), icoIndicator_4 g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.expInProof_8 L := mul_pos g.hValuePos (Real.exp_pos _)
  have hEvalEqZero_3 := hT.submoduleIffSub α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [hEvalEqZero_3.1]) hT.valuePos_10
  have h1 := integrableIocIndicator (B := mGe m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrableIcoIndicator g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases hFinsuppIdentity : μ ≤ g.expInProof_8 L
    · rw [logExpEqTowerConstants hR hT hE α a d hμ0 hFinsuppIdentity]
      have hf : iocIndicator (mGe m) (2 ^ h) (g.expInProof_8 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 hFinsuppIdentity h'.1) _
      have ht : icoIndicator_4 g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold icoIndicator_4
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have isIntegralInProof_182 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.expInProof_8 L ≤ g.β * Real.exp (i * g.η) := by
          unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast isIntegralInProof_182) g.hValuePos_2.le)) g.hValuePos.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 hFinsuppIdentity)
      simp [hf, ht]
    · have hExpEqLtOfNotGe : g.expInProof_8 L < μ := lt_of_not_ge hFinsuppIdentity
      refine (div_le_div_of_nonneg_right (logExpLeExp hR hT hE α a hd hExpEqLtOfNotGe) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold iocIndicator rangeFilter_31
        by_cases hUnivNeMeasure : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.expInProof_8 L) _ from ⟨hExpEqLtOfNotGe, hUnivNeMeasure⟩)]
          simp [hUnivNeMeasure]
        · rw [Set.indicator_of_notMem (fun h' => hUnivNeMeasure h'.2)]
          simp [hUnivNeMeasure]
      · unfold icoIndicator_4
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hValuePos_29 : μ ∈ g.tendstoGtElimDistinct i
        · rw [Set.indicator_of_mem hValuePos_29, Set.indicator_of_mem hValuePos_29, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem hValuePos_29, Set.indicator_of_notMem hValuePos_29, zero_mul, zero_div]

theorem icoLeLog (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ioiTowerConstants hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.expInProof_8 L := mul_pos g.hValuePos (Real.exp_pos _)
  have hEvalEqZero_3 := hT.submoduleIffSub α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [hEvalEqZero_3.1]) hT.valuePos_10
  have hWLeD := hT.valuePos_10
  have hHyx := hE.1 α hα
  have hZModDistinct_2 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast hZModDistinct_2
  have hLe_96 : memIcc (mGe m) ≤ m := by
    unfold memIcc mGe
    omega
  have coeFinsetProd_2 : L ≤ iA α := (hT.tiles α hα).1
  have hExpEqZeroLe : g.expInProof_8 L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.hLe_7
  have hjuImpl : g.expInProof_8 L ≤ g.β * Real.exp (iA α * g.η) := by
    have hPowEqBy_34 := hHyx.2.2.1
    nlinarith
  have hMaxNonnegativeLeM : 0 < (m : ℝ) * wd / g.expInProof_8 L := div_pos (by positivity) hj
  have differentiableOnEqExp : Real.log (g.β * Real.exp (iA α * g.η) / g.expInProof_8 L) ≤
      Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.hLe_3
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := hHyx.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.expInProof_8 L ≤ (m : ℝ) * wd / g.expInProof_8 L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.expInProof_8 L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj hjuImpl) hj) hle
      _ = _ := by rw [Real.log_mul hMaxNonnegativeLeM.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hOneBound_24 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      iocIndicator (mGe m) (2 ^ h) (g.expInProof_8 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      iocIndicator (mGe m) (2 ^ h) (g.expInProof_8 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (rangeLeLog_10 hj hjuImpl hw hLe_96 _).trans
      (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _))
  have hOneBound_31 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      icoIndicator_4 g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have honeImpl : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        icoIndicator_4 g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [ioiEqIco, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.hValuePos_2.le
      refine (icoLeAdd g _ _ hw _ _ coeFinsetProd_2).trans ?_
      have : (memIcc (mGe m) : ℝ) ≤ m := by exact_mod_cast hLe_96
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => honeImpl a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), iocIndicator (mGe m) (2 ^ h) (g.expInProof_8 L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), icoIndicator_4 g (mGe m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          ioiBound_4 hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hOneBound_24 hOneBound_31

end

end ZeroFreeHalfPlane
