module

public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private theorem measureIdentity_51 (x y : L2Filtration L) (c d : ℝ) :
    jointRankMeasure (x.shift c) (y.shift d) = (jointRankMeasure x y).map fun p => (p.1 + c, p.2 + d) := by
  apply measureIdentity; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    natAbsEqStep, natAbsEqStep, ← jointRankMeasure_Ici_prod_Ici]
  congr 1; ext p; simp [Prod.le_def]

theorem measureIdentity_19 (x y : L2Filtration L) (c : ℝ) :
    jointRankMeasure (x.shift c) y = (jointRankMeasure x y).map fun p => (p.1 + c, p.2) := by
  simpa only [natAbsEqX, add_zero] using measureIdentity_51 x y c 0

private theorem measurableGt (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem measureIdentity_41 (x y : L2Filtration L) (a : ℝ) :
    jointRankMeasure (ofLatticeElement (x.step a)) y = (jointRankMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply measureIdentity; intro s b
  rw [map_measureReal_apply ((measurableGt a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), stepEqBot_2]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← measureEqStep_3 x y b]; congr 1
  on_goal 2 => rw [← jointRankMeasure_Ici_prod_Ici]; congr 1
  on_goal 3 => rw [bot_inf_eq, CompleteRankLattice.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem measureIdentity_7 (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_jointRankMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measureIdentity_6 (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_jointRankMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable (by norm_num)
theorem integrableGtMeasure_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure_2 x y).integrable (by norm_num)
theorem integrableGtMeasure_4 (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable_mul (memLpGtMeasure_2 x y)

theorem matrixIdentity_33 (x y : L2Filtration L) (c : ℝ) : conePairing (x.shift c) y = conePairing x y + c * y.firstMoment := by
  rw [lowIdentity, lowIdentity, measureIdentity_19, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrableGtMeasure_4 x y) ((integrableGtMeasure_2 x y).const_mul c),
    integral_const_mul, ← measureIdentity_6 x]

theorem matrixIdentity_26 (x y : L2Filtration L) (c : ℝ) : conePairing x (y.shift c) = conePairing x y + c * x.firstMoment := by
  rw [matrixIdentity, matrixIdentity_33, matrixIdentity]

theorem natAbsEqConst (c : ℝ) : (0 : L2Filtration L).shift c = const c :=
  L2Filtration.ext (funext fun a => by simp only [natAbsEqStep, stepEqBot, constEqBot, sub_nonpos])

theorem matrixEqMul (c : ℝ) (y : L2Filtration L) : conePairing (const c) y = c * y.firstMoment := by
  rw [← natAbsEqConst, matrixIdentity_33, matrixEqZero_2, zero_add]

theorem natAbsEqAdd (x : L2Filtration L) (c : ℝ) : (x.shift c).firstMoment = x.firstMoment + c * totalRank L := by
  rw [measureIdentity_7 _ x, measureIdentity_19, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrableGt_2 x x) (integrable_const c), measureIdentity_5, ← measureIdentity_7, mul_comm]

theorem aMemIcc {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.rankMeasure, a ∈ Icc (-R) R := by
  have hlo : x.rankMeasure (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, realEqStep_2, h₁]; simp [totalRank]
  have hupImpl : ∀ a > R, x.rankMeasure (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, rankMeasure_Ici_eq_val_step, h₂ a ha, CompleteRankLattice.val_bot]
  have hhi : x.rankMeasure (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => hupImpl (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem mulIdentity_2 (t : ℝ≥0) (x : L2Filtration L) : (t • x).firstMoment = t * x.firstMoment := by
  rw [arithmeticActionLeftMulMatrix, measureIdentity_7 _ (dilate 1 x), measureIdentity_13, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← measureIdentity_7]

theorem matrixEqMeasure_2 (x y : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointRankMeasure x y := by
  rw [lowIdentity, measureIdentity_41, integral_map
    ((measurableGt a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem stepEqS_2 (S : L) : (ofLatticeElement S).step 1 = S :=
  stepEqS S one_pos le_rfl

theorem matrixEqStep_2 (x y : L2Filtration L) (a b : ℝ) :
    conePairing (ofLatticeElement (x.step a)) (ofLatticeElement (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [matrixEqMeasure_2, measureIdentity_8 (ofLatticeElement (y.step b)) x, measureIdentity_41,
    integral_map measurable_swap.aemeasurable
      (by exact (measurableGt a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurableGt b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurableGt a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← jointRankMeasure_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem matrixIdentity_29 (S T : L) : conePairing (ofLatticeElement S) (ofLatticeElement T) = val (S ⊓ T) := by
  simpa only [stepEqS_2] using matrixEqStep_2 (ofLatticeElement S) (ofLatticeElement T) 1 1

theorem topEqConst : ofLatticeElement (⊤ : L) = const 1 :=
  L2Filtration.ext (funext fun a => by
    rw [stepEqBot_2, constEqBot]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem botEqZero : ofLatticeElement (⊥ : L) = 0 :=
  L2Filtration.ext (funext fun a => by rw [stepEqBot_2, stepEqBot]; split_ifs <;> rfl)

theorem matrixIdentityEq (S : L) : (ofLatticeElement S).firstMoment = val S := by
  rw [← one_mul (ofLatticeElement S).firstMoment, ← matrixEqMul, ← topEqConst, matrixIdentity_29, top_inf_eq]

theorem valueEqZero_6 : (0 : L2Filtration L).firstMoment = 0 := by rw [← botEqZero, matrixIdentityEq, CompleteRankLattice.val_bot]

theorem cardEqC (c : ℝ) : (const c : L2Filtration L).firstMoment = c * totalRank L := by
  rw [← natAbsEqConst, natAbsEqAdd, valueEqZero_6, zero_add]

theorem powIdentity_5 (S : L) : radius (ofLatticeElement S) ^ 2 = val S := by
  rw [← matrixEqPow, matrixIdentity_29, inf_idem]

theorem powEqIntegral (x : L2Filtration L) : radius x ^ 2 = ∫ a, a ^ 2 ∂x.rankMeasure := by
  rw [← matrixEqPow, lowIdentity, measureIdentity_12, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem stepIdentityEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) :
    (mapRankPreserving f hvImpl ht x).rankMeasure = x.rankMeasure :=
  measureExtOfIciEq _ fun a => by rw [rankMeasure_Ici_eq_val_step, stepIdentity_2, hvImpl]

theorem measurableSndEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) :
    (mapRankPreserving f hvImpl ht x).firstMoment = x.firstMoment := by
  simp only [firstMoment, stepIdentityEq]

theorem distIdentity_30 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : L2Filtration L) : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  have hl : jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y :=
    measureIdentity _ _ fun a b => by rw [jointRankMeasure_Ici_prod_Ici, stepIdentity_2, stepIdentity_2, ← hi, hvImpl]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_integral_sq_sub, dist_sq_eq_integral_sq_sub, hl]

theorem distIdentity_17 (x y : L2Filtration L) (c : ℝ) : dist (x.shift c) (y.shift c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_integral_sq_sub, dist_sq_eq_integral_sq_sub, measureIdentity_51,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem powBoundInProof_60 {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    radius x ^ 2 ≤ R ^ 2 * totalRank L := by
  rw [powEqIntegral]
  calc ∫ a, a ^ 2 ∂x.rankMeasure ≤ ∫ _, R ^ 2 ∂x.rankMeasure :=
        integral_mono_ae (memLpInProof x).integrable_sq (integrable_const _)
          ((aMemIcc h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * totalRank L := by rw [integral_const, rankMeasure_univ, smul_eq_mul, mul_comm]

private theorem integrableGtVolume (x y : L2Filtration L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointRankMeasure x y)) := by
  refine Integrable.mono' (((integrableGtMeasure_2 x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem intervalIntegrableGtMatrix (x y : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => conePairing (ofLatticeElement (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [matrixEqMeasure_2]
  exact (integrableGtVolume x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem matrixIdentity_60 {x : L2Filtration L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : L2Filtration L) : conePairing x y = -R * y.firstMoment + ∫ a in -R..R, conePairing (ofLatticeElement (x.step a)) y := by
  have hae : ∀ᵐ p ∂jointRankMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointRankMeasure]; exact aMemIcc h₁ h₂)
  have hinImpl : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [matrixEqMeasure_2]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (integrableGtVolume x y (-R) R), integral_congr_ae (hae.mono fun p hp => hinImpl p hp),
    integral_add (integrableGtMeasure_4 x y) ((integrableGtMeasure_2 x y).const_mul R),
    integral_const_mul, ← measureIdentity_6, lowIdentity]
  ring

end L2Filtration

end ArithmeticProofFramework
