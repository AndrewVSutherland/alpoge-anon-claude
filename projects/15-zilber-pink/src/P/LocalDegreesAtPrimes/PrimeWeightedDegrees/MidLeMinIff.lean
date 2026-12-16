module
public import P.GaussianGeometryEstimates.Ultralimits.Length
import P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L] {a : ℝ} {k : ℝ≥0} {y u v : L2Filtration L}

def minMax_10 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def maxMin_9 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem minMaxNonneg (t : ℝ) : 0 ≤ minMax_10 a k t ∧ minMax_10 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem maxMinEqId : maxMin_9 a k + minMax_10 a k = id := by
  funext t
  simp only [Pi.add_apply, id, maxMin_9, minMax_10, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem monotoneId : PrimesPminLogPminData id := ⟨monotone_id, 1, fun t => by simp⟩

theorem minMax_8 (a : ℝ) (k : ℝ≥0) : PrimesPminLogPminData (minMax_10 a k) := by
  refine ⟨fun s t h => by unfold minMax_10; gcongr, k, fun t => ?_⟩
  have m := minMaxNonneg (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem maxMin_8 (a : ℝ) (k : ℝ≥0) : PrimesPminLogPminData (maxMin_9 a k) := by
  refine ⟨fun s t h => by unfold maxMin_9; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (maxMinEqId (a := a) (k := k)) t
  have m := minMaxNonneg (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem lipschitzWithMaxMin (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (maxMin_9 a k) := by
  rw [show maxMin_9 a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : L2Filtration L := comp (minMax_10 a k) (minMax_8 a k) y

def sumMemSubmodule_2 (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : L2Filtration L := comp (maxMin_9 a k) (maxMin_8 a k) y

theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : sumMemSubmodule_2 a k y ⊞₂ mid a k y = y := by
  rw [distEvalIffEq, sumMemSubmodule_2, mid,
    IntegralMapAemeasurableTheory.addIdentity_190 _ _ _ _ (maxMinEqId ▸ monotoneId)]
  simp only [maxMinEqId, L2Filtration.monotoneIdEqX]

theorem midEqStep (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact IntegralMapAemeasurableTheory.stepEqTop_4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_
    simp only [minMax_10, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact IntegralMapAemeasurableTheory.stepEqBot_4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)

theorem stepIdentity_10 (c : ℝ) : (sumMemSubmodule_2 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold sumMemSubmodule_2
  have := k.coe_nonneg
  split_ifs <;> refine IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_ <;>
    simp only [maxMin_9, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem stepEqBot_9 (T : L) (c : ℝ) :
    (k • ofLatticeElement T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [arithmeticActionLeftMulMatrix, zModEqCone, ite_eq_left rfl, constEqBot, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [stepBoundInProof hk, stepEqBot_2]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem midInProof : (mid a k y).LowStepFtopData k where
  low c hc := by rw [midEqStep, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [midEqStep, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem lowStepIdentity {r : ℝ} (h : y.LowStepFtopData r) : (sumMemSubmodule_2 a k y).LowStepFtopData (r + k) where
  low c hc := by rw [stepIdentity_10]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [stepIdentity_10]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem natAbsInProof_9 {r c s : ℝ} (h : y.LowStepFtopData r) (hc : |c| ≤ s) :
    (y.shift c).LowStepFtopData (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [natAbsEqStep]; exact h.low _ (by linarith),
    fun b hb => by rw [natAbsEqStep]; exact h.high _ (by linarith)⟩

theorem distBound_62 (u v : L2Filtration L) : dist (sumMemSubmodule_2 a k u) (sumMemSubmodule_2 a k v) ≤ dist u v := by
  simpa [sumMemSubmodule_2] using (L2Filtration.lipschitzWithInProof_4 (maxMin_8 a k) (lipschitzWithMaxMin a k)).dist_le_mul u v

theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ofLatticeElement (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have subMembership : PrimesPminLogPminData ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • ofLatticeElement (y.step j) = comp ψ subMembership y := by
    ext c
    rw [stepEqBot_9]
    split_ifs with hc hc'
    · exact (IntegralMapAemeasurableTheory.stepEqTop_4 _ _ fun b => hc.trans (hψ b).1).symm
    · refine (IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (IntegralMapAemeasurableTheory.stepEqBot_4 _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, L2Filtration.distEqIntegral, ← ResidueGeometry.DiracSFiniteTheory.realEqStep_3 y (by linarith)]
  calc ∫ t, (minMax_10 a k t - ψ t) ^ 2 ∂y.rankMeasure
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.rankMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [minMax_10, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def StepCondition_12 (y u : L2Filtration L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem stepConditionMid : StepCondition_12 y (mid a k y) := fun c => by
  rw [midEqStep]
  split_ifs <;> simp

theorem stepCondition_5 : StepCondition_12 y (sumMemSubmodule_2 a k y) := fun c => by
  rw [stepIdentity_10]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem StepCondition_12.natAbsInProof (h : StepCondition_12 y u) (c : ℝ) : StepCondition_12 y (u.shift c) := fun d => by
  rw [natAbsEqStep]
  exact h _

theorem StepCondition_12.stepCondition_7 (h : StepCondition_12 y u) (h' : StepCondition_12 y v) : StepCondition_4 u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem distBound_41 {r : ℝ≥0} (h : v.LowStepFtopData r) (u : L2Filtration L) : dist u (u.truncate r) ≤ 2 * dist u v :=
  distBound_53 h

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
