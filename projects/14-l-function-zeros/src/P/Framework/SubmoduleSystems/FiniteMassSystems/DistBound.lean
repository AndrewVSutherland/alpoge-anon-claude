module
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.IocSubsetIoiSelfVolumeRealIocOfLeTheory
open RadialMetricAction RealValuedLattice L2Filtration
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

private theorem relBound_51 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hx : x.LowStepFtopData R) (hy : y.LowStepFtopData R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    integratedRelativeRank x y r ≤ integratedRelativeRank x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc integratedRelativeRank x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => relNonneg _ _)
            ((integrableGtRel x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, relEqZero (out a ha)]
            exact relNonneg _ _
      _ = integratedRelativeRank x' y' r + 2 * R * δ := by
          rw [integral_add (integrableGtRel x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold L2Filtration.integratedRelativeRank
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : integratedRelativeRank x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => relEqZero (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact valueNonneg_34 _ _ _

private theorem ioiBound_5 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.LowStepFtopData R)
    (hy : y.LowStepFtopData R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, integratedRelativeRank x y r ≤ (∫ r in Ioi 0, integratedRelativeRank x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, integratedRelativeRank x y r
      ≤ ∫ r in Ioi 0, (integratedRelativeRank x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrableOnIoi x y) ((integrableOnIoi x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => relBound_51 hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, integratedRelativeRank x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrableOnIoi x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem distEqIoi_3 {M : Type*} [CompleteRankLattice M] (x y : L2Filtration M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, integratedRelativeRank x y r) + ∫ r in Ioi 0, integratedRelativeRank y x r) := by
  rw [distEqIoi, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (valueNonneg_34 _ _ _) (valueNonneg_34 _ _ _))),
    integral_add (integrableOnIoi x y) (integrableOnIoi y x)]

theorem distBound_193 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.LowStepFtopData R)
    (hy : y.LowStepFtopData R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [distEqIoi_3, distEqIoi_3]
  linarith [ioiBound_5 hR hx hy h, ioiBound_5 hR hy hx h']

theorem relBound_69 (O S T : L) : rel S T ≤ rel (isLocalRingResidueField O ⊤ S) (isLocalRingResidueField O ⊤ T) + val O := by
  have e : rel (isLocalRingResidueField O ⊤ S) (isLocalRingResidueField O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [RealValuedLattice.rel, CompleteRankLattice.subIdentity_19, CompleteRankLattice.subIdentity_19, sub_sub_sub_cancel_right]; rfl
  have k := relEqSub_2 (S ⊔ O) (T ⊔ O)
  rw [RealValuedLattice.rel] at k
  rw [e, inf_top_eq, inf_top_eq, relEqSub_2 S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    RealValuedLattice.strictMonotoneLe (sup_le_sup le_sup_left le_sup_left)
  linarith [RealValuedLattice.val_sup_add_val_inf T O, CompleteRankLattice.padicValRatNonneg (T ⊓ O)]

theorem distBound_110 (x y : L2Filtration L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (finrankBound O ⊤ x) (finrankBound O ⊤ y) + ε := by
  obtain ⟨n, hxn, hynImpl⟩ : ∃ n : ℕ, dist x (x.truncate n) < ε / 8 ∧ dist y (y.truncate n) < ε / 8 :=
    (((tendstoGtDist_2 x).eventually (gt_mem_nhds (by positivity))).and
      ((tendstoGtDist_2 y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with hSubmoduleConditionEqMaxSubmodule
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := distBound_193 (x' := finrankBound O ⊤ (x.truncate n)) (y' := finrankBound O ⊤ (y.truncate n)) hR
    (lowIteEqLeft x n) (lowIteEqLeft y n) (fun a b => relBound_69 O _ _)
    (fun a b => relBound_69 O _ _)
  have hSumEqDivLeIff : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hSumEqDivLeIff 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.truncate n) (y.truncate n) ≤ dist (finrankBound O ⊤ (x.truncate n)) (finrankBound O ⊤ (y.truncate n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := finrankBound O ⊤ (x.truncate n)) (y := finrankBound O ⊤ (y.truncate n))) hε.le]
  have lx : dist (finrankBound O ⊤ x) (finrankBound O ⊤ (x.truncate n)) ≤ dist x (x.truncate n) := by
    simpa using (lipschitzWithFinrankBound O ⊤).dist_le_mul x (x.truncate n)
  have ly : dist (finrankBound O ⊤ y) (finrankBound O ⊤ (y.truncate n)) ≤ dist y (y.truncate n) := by
    simpa using (lipschitzWithFinrankBound O ⊤).dist_le_mul y (y.truncate n)
  linarith [dist_triangle4 x (x.truncate n) (y.truncate n) y, dist_comm y (y.truncate n),
    dist_triangle4 (finrankBound O ⊤ (x.truncate n)) (finrankBound O ⊤ x) (finrankBound O ⊤ y) (finrankBound O ⊤ (y.truncate n)),
    dist_comm (finrankBound O ⊤ (x.truncate n)) (finrankBound O ⊤ x)]

theorem distBound_111 {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y]
    [IsCompleteCAT0 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (IsCompleteCAT0.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, IsCompleteCAT0.mid, IsCompleteCAT0.distIdentity_13 x y mulMemOfReal]; ring))
  have hy : dist (f (IsCompleteCAT0.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [IsCompleteCAT0.mid, IsCompleteCAT0.distIdentity_16 x y mulMemOfReal]; ring))
  have cn := IsCompleteCAT0.distBound_20 (f x) (f y) (f (IsCompleteCAT0.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (IsCompleteCAT0.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • IsCompleteCAT0.mid (f x) (f y) from rfl, RadialMetricAction.dist_smul_eq_mul]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end ArithmeticProofFramework.IocSubsetIoiSelfVolumeRealIocOfLeTheory
