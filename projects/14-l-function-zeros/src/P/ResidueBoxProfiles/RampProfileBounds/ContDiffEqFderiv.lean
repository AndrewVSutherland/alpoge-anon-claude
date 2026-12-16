module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.ConeBound
public import P.ResidueBoxProfiles.ShiftedFamilyCores.SysCone
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MeasurableConditionIoc
public import P.GaloisPrimeEstimates.TowerConstants.IoiBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.HUIoo

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.IndicatorLeSelfPunitProdTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

namespace IndicatorLeSelfPunitProdTheory_2

theorem measurableCondition_13 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a) (hmn : m ≤ n) : MeasurableCondition n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def contDiffEqFderiv (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem measurableSetInProof_27 (h η : ℝ) (k₀ : ℤ) : MeasurableSet (expLog_3 h η k₀) := by
  have : expLog_3 h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (logInProof_13 η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem measurableCondition_60 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : MeasurableCondition n (contDiffEqFderiv h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold contDiffEqFderiv
    split_ifs
    · exact (measurable_const.indicator (measurableSetInProof_27 h η k₀))
    · exact measurable_const
  · unfold contDiffEqFderiv
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold contDiffEqFderiv
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold contDiffEqFderiv
    rw [if_neg (by omega)]
    rfl

theorem measureLeLog (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (hOneStrictBound_2 : 1 ≤ Θ) :
    (logMeasure p).real (expLog_3 h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (logInProof_13 η * η) with hB
  have hA0Impl : 0 < A := by positivity
  have hFrameIdentity_4 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have hLogBound_55 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (logInProof_13 η : ℝ) * η < Real.log 2 + η := by
    have h1 : (logInProof_13 η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : expLog_3 h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : logMeasure p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (logMeasure p).real (expLog_3 h η k₀) ≤ (logMeasure p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := ZeroFreeHalfPlane.HcposHceilTheory.measureLeENNReal p hA0Impl hAB
    have differentiableOnEqExp : Real.log (B / A) = (logInProof_13 η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (logMeasure p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA0Impl).2 hAB)
      rw [measureReal_def]
      calc ((logMeasure p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : expLog_3 h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
    linarith

theorem coneLeMeasure (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    ZeroFreeHalfPlane.Cone.finrankZMod p n (a + contDiffEqFderiv h η r k₀) a ≤ r * ((10 * η) ^ 2 * (logMeasure p).real (expLog_3 h η k₀)) := by
  unfold ZeroFreeHalfPlane.Cone.finrankZMod
  have htermImpl : ∀ m ∈ Finset.range n, ArithmeticProofFramework.PrimePowerModules.hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p ((a + contDiffEqFderiv h η r k₀) m)) (ZeroFreeHalfPlane.aevalEqRange p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (logMeasure p).real (expLog_3 h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have hptImpl : ∀ μ, (((ZeroFreeHalfPlane.aevalEqRange p ((a + contDiffEqFderiv h η r k₀) m)) μ : ℝ) - (ZeroFreeHalfPlane.aevalEqRange p (a m)) μ) ^ 2 ≤
        (expLog_3 h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases hIooIdentity : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
      · have e1 : ZeroFreeHalfPlane.aevalEqRange p ((a + contDiffEqFderiv h η r k₀) m) μ = a m μ + contDiffEqFderiv h η r k₀ m μ := by
          simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hIooIdentity]
        have e2 : ZeroFreeHalfPlane.aevalEqRange p (a m) μ = a m μ := by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hIooIdentity]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ expLog_3 h η k₀
        · by_cases hm : m < r
          · simp [contDiffEqFderiv, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [contDiffEqFderiv, hm, hw, Set.indicator_apply, hc]
        · simp [contDiffEqFderiv, hw, Set.indicator_apply]
      · have e1 : ZeroFreeHalfPlane.aevalEqRange p ((a + contDiffEqFderiv h η r k₀) m) μ = 0 := by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hIooIdentity]
        have e2 : ZeroFreeHalfPlane.aevalEqRange p (a m) μ = 0 := by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hIooIdentity]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold ArithmeticProofFramework.PrimePowerModules.hasSumGtSum
    have hint : Integrable (fun μ => (expLog_3 h η k₀).indicator (fun _ => c) μ) (logMeasure p) :=
      (integrable_const c).indicator (measurableSetInProof_27 h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall hptImpl)
    rw [integral_indicator_const _ (measurableSetInProof_27 h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, ArithmeticProofFramework.PrimePowerModules.hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p ((a + contDiffEqFderiv h η r k₀) m)) (ZeroFreeHalfPlane.aevalEqRange p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (logMeasure p).real (expLog_3 h η k₀) else 0) :=
        Finset.sum_le_sum htermImpl
    _ = r * ((10 * η) ^ 2 * (logMeasure p).real (expLog_3 h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end IndicatorLeSelfPunitProdTheory_2

open IndicatorLeSelfPunitProdTheory_2 in
theorem zModGeRangeIdentity : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      dist ((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ •
          ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => toNNRealOfApply h η β r k₀ i) E (some 0))
        (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => fun l => (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hβ := hN.hValuePos
  have hr1 := hN.hOneLeR
  have hIndicatorApply_2 : η ≤ 1 / 2000 := by have := hN.hLe_3; have := hN.hLe_12; linarith
  have hLe_62 : η ≤ 1 / 50 := by linarith
  have hValueNonneg_67 : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.hLe_12]
    linarith [hR.hLe_21]
  have hrn : r ≤ sc.n := hR.r_le
  have hRHSImpl : 0 ≤ 10 * η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r), ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold ShiftedCoefficientFamilies.coreInProof_5; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change radius _ ≤ _
    rw [RadialMetricAction.valuationIdentity_3]
    have : radius (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact hRHSImpl
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : MixedSampleSpace → Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with spaceInProof_38
  have hZImpl : IsUniformLocal Z :=
    ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowCongr (Equiv.punitProd (Fin (artinLSeriesCutOutInWeight β r + 1))) (Equiv.refl _))
  have hT : ∀ a : FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r), ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      coneRev S sc.n a Z (some 0) := by
    intro a
    unfold ShiftedCoefficientFamilies.coreInProof_5
    simp only [h7, ↓reduceDIte]
    simp [boxSum, boxEqTop, hS, spaceInProof_38]
  set s : FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r) := fun l => (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η with hs
  set b : FinSignTypeAttributeData (artinLSeriesCutOutInWeight β r) := fun _ => contDiffEqFderiv h η r k₀ with hb
  have hsTImpl : MeasurableConditionCondition sc.n s := fun l => measurableCondition_13 (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 _
    (logInProof_68 hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη hLe_62).1 hrn
  have hbT : MeasurableConditionCondition sc.n b := fun _ => measurableCondition_60 h η k₀ hrn
  have hAddIdentity_431 : MeasurableConditionCondition sc.n (s + b) := fun l => ZeroFreeHalfPlane.FrameRangeBoundCondition.measurableConditionGtAdd (hsTImpl l) (hbT l)
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    unfold artinLSeriesCutOutInWeight_2; exact_mod_cast (by omega : 0 < artinLSeriesCutOutInWeight β r + 2 * r)
  have ht0Impl : (0 : ℝ) < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_3; positivity
  set t3Impl : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r with addBound_7
  have hMulIdentity_372 : (t3Impl : ℝ) = 3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by
    rw [addBound_7, NNReal.coe_mul, rangeIdentity_4, Real.coe_toNNReal _ ht0Impl.le]; push_cast; ring
  have hIndicatorApply : t3Impl ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [hMulIdentity_372, NNReal.coe_zero] at this
    linarith
  have hm : toNNRealOfApply h η β r k₀ i = t3Impl • (s + b) := by
    have valuationIdentity_252 : 0 ≤ 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by nlinarith [ht0Impl]
    have hMulEqMulPos_11 : 0 ≤ 30 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * η := by have := mul_pos ht0Impl hη; nlinarith
    have hMulLeU_2 : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ expLog_3 h η k₀ <;>
      simp [toNNRealOfApply, hs, hb, contDiffEqFderiv, hj, hw, Set.indicator_apply, hMulIdentity_372, max_eq_left valuationIdentity_252, max_eq_left hMulEqMulPos_11,
        max_eq_left hMulLeU_2] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have hMulLeT : MeasurableConditionCondition sc.n (toNNRealOfApply h η β r k₀ i) := by
    rw [hm]; exact fun l => ZeroFreeHalfPlane.LocHeadConsTheory.measurableCondition_10 (hAddIdentity_431 l) t3Impl
  have hL : t3Impl⁻¹ • coneRev S sc.n (toNNRealOfApply h η β r k₀ i) Z (some 0) = coneRev S sc.n (s + b) Z (some 0) := by
    rw [← coneRevEq S hMulLeT t3Impl⁻¹ hZImpl, hm, smul_smul, inv_mul_cancel₀ hIndicatorApply, one_smul]
  rw [hT, hT, hL]
  have hd := ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory.distEqCone_3 S hZImpl hAddIdentity_431 hsTImpl (some 0)
  have hIcoInclusion := measureLeLog (P : ℕ) hh hη hR.expBound_4 (by linarith)
  have hLBound_3 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have mulLeAdd : ∀ l, ZeroFreeHalfPlane.Cone.finrankZMod (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : ZeroFreeHalfPlane.Cone.finrankZMod (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (logMeasure (P : ℕ)).real (expLog_3 h η k₀)) :=
      coneLeMeasure (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hIcoInclusion.trans hLBound_3) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (coneRev S sc.n (s + b) Z (some 0)) (coneRev S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) := by
    rw [hd]
    calc ∑ l, ZeroFreeHalfPlane.Cone.finrankZMod (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => mulLeAdd l
      _ = (10 * η) ^ 2 * (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.IndicatorLeSelfPunitProdTheory
