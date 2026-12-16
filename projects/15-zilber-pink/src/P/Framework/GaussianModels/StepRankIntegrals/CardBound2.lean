module
public import P.Framework.GaussianModels.StepRankIntegrals.SubLeCard
public import P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory FiniteMassSubmoduleSystem
universe u

section BoundCondition
variable {L : Type*} [CompleteRankLattice L] {Z y : L2Filtration L} {ξ : ℝ}

theorem stepBoundInProof_46 (hy : y.LowStepFtopData ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := L2Filtration.stepBoundInProof_3 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem stepBoundInProof_49 (hy : y.LowStepFtopData ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), L2Filtration.stepEqIcc]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem stepBoundInProof_67 {ϱ : ℝ≥0} (hLamBound_3 : ϱ ≠ 0) (hy : y.LowStepFtopData ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  L2Filtration.stepBoundInProof hLamBound_3 Z _ ▸ stepBoundInProof_46 hy b

private theorem stepBoundInProof_64 {ϱ : ℝ≥0} (hLamBound_3 : ϱ ≠ 0) (hy : y.LowStepFtopData ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  L2Filtration.stepBoundInProof hLamBound_3 Z _ ▸ stepBoundInProof_49 hy b

def cardBound (z : L2Filtration L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem cardBoundNonneg (z : L2Filtration L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cardBound z g r :=
  sub_nonneg.2 (L2Filtration.strictMonotoneLe (z.anti (by linarith)))

theorem tendstoCardBound {z : L2Filtration L} {g : ℝ} (sumLeMul : z.rankMeasure {g} = 0) : Tendsto (cardBound z g) (𝓝 0) (𝓝 0) := by
  have c := (L2Filtration.continuousAtGtStep z sumLeMul).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end BoundCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.SubAntiAntitoneCastSuccLeSuccData) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).LowStepFtopData ξ)
  {ϱ : ℝ≥0} (hLamBound_3 : ϱ ≠ 0)
include hg hy hLamBound_3

omit [Fintype κ] in
theorem stepBoundInProof_57 {b : ℝ} (j : Fin (C.n + 1)) (signIdentity : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at signIdentity
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine signIdentity.imp (fun l i => (z.anti ?_).trans (stepBoundInProof_67 hLamBound_3 (hy i) b)) fun l i => (stepBoundInProof_64 hLamBound_3 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem stepLeIoo (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) (b : ℝ) :
    rank (columnSpan v fun i => (ϱ • z ⊞₂ y i).step b) - rank (columnSpan v fun i => C.subInProof_32 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * cardBound z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (cardBoundNonneg z _ (by positivity))
  by_cases isOpenMemTarget : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := isOpenMemTarget
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (subLeCard_2 hvImpl C (fun i => stepBoundInProof_67 hLamBound_3 (hy i) b) (fun i => stepBoundInProof_64 hLamBound_3 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (L2Filtration.strictMonotoneLe (z.anti ?_)) (L2Filtration.strictMonotoneLe (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at isOpenMemTarget
    rw [leAntisymmImageGt hvImpl C fun k => stepBoundInProof_57 C hg hy hLamBound_3 k (isOpenMemTarget k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem stepConditionLeCard (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) :
    jd v (fun i => ϱ • z ⊞₂ y i) 0 - jd v (fun i => C.stepCondition_4 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.grImpl.mass = 1 := by
    rw [← hm]
    show rank (⊤ : C.grImpl.Sub Unit) = rank (⊤ : M.Sub Unit)
    rw [← (C.submoduleSystemIff_2 Unit).choose_spec.2.1]
    exact (C.submoduleSystemIff_2 Unit).choose_spec.1 ⊤
  have I₁ := integrableInProof_2 hm hvImpl (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrableInProof_2 hm' hvImpl (fun i => C.stepCondition_4 (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * cardBound z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [jd, jd, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := stepLeIoo C hg hy hLamBound_3 hvImpl hξ b
    simp only [stepCard, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy hLamBound_3 [Fintype ρ] [DecidableEq ρ] in
theorem tendstoGeCard (sumLeMul : ∀ a, z.rankMeasure {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendstoCardBound (sumLeMul (g j))).comp r).const_mul _).const_mul _

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
