module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem iocIdentity_22 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem iocEqAdd (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [iocIdentity_22, ih]; push_cast; ring_nf

theorem iocSucc {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (evalBoundInProof : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, iocIdentity_22,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (evalBoundInProof t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

private theorem aLeAdd_3 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem mulLtAdd {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem LowStepFtopData.mono {x : L2Filtration L} {R R' : ℝ} (h : LowStepFtopData x R) (le : R ≤ R') : LowStepFtopData x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem LowStepFtopData.smul {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (ξ : ℝ≥0) : LowStepFtopData (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.valueEqZero_3]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [stepEqBot] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [stepBoundInProof hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem LowStepFtopData.lamIdentity_2 {x : L2Filtration L} {R : ℝ≥0} (h : LowStepFtopData x R) : x.truncate R = x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem LowStepFtopData.filterLeB {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (hR : 0 ≤ R) (hm : totalRank L ≤ 1) :
    radius x ≤ R := by
  nlinarith [valueNonneg x, powBoundInProof_60 (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem stepBoundInProof_7 (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := by
  rw [inlBoundEqStep, zero_add, sub_zero]
  exact x.anti (aLeAdd_3 hδ a)

theorem LowStepFtopData.inlBound {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) :
    LowStepFtopData (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [inlBoundEqStep, zero_add, sub_zero]
  · exact h.low _ (by linarith [mulLtAdd hδ a])
  · exact h.high _ (by linarith [aLeAdd_3 hδ a])

theorem LowStepFtopData.rangeInlBound_2 {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [inlBoundEqStep, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem LowStepFtopData.inlBoundEqIoc {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.inlBound hδ
  rw [integralEqIoc hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [inlBoundEqStep, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [inlBoundEqStep, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem LowStepFtopData.stepIoc {x : L2Filtration L} {R φ ε δ : ℝ} (h : LowStepFtopData x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (evalBoundInProof : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalRank L + 2 * K * ε) := by
  have hSqrtIdentity_2 : 0 ≤ (K : ℝ) * δ := by positivity
  have H := iocSucc hδ hφ
    (fun a b => (integrableGtStep_3 fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => strictMonotoneLe (x.anti hab)) evalBoundInProof (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold totalRank
  gcongr
  exact sub_le_self _ (padicValRatNonneg _)

theorem distIdentity_14 (hm : totalRank L = 1) (x : L2Filtration L) (c : ℝ) : dist (x.shift c) x = |c| := by
  have hsq : dist (x.shift c) x ^ 2 = c ^ 2 := by
    rw [dist_sq_eq_integral_sq_sub, measureIdentity_19, measureIdentity_12, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, rankMeasure_univ, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem subLeDist_2 (hm : totalRank L = 1) (x y : L2Filtration L) : |x.firstMoment - y.firstMoment| ≤ dist x y := by
  have : IsProbabilityMeasure (jointRankMeasure x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using measureIdentity_5 x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x y) := (memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)
  have hvImpl := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at hvImpl
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_integral_sq_sub, measureIdentity_7 x y, measureIdentity_6 x y,
    ← integral_sub (integrableGt_2 x y) (integrableGtMeasure_2 x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at hvImpl
  linarith

theorem distBound_103 (hm : totalRank L = 1) (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ 2 * dist x y := by
  have e : y.shiftByNegFirstMoment = (y.shift (-x.firstMoment)).shift (x.firstMoment - y.firstMoment) := by
    rw [natAbsIdentity, L2Filtration.shiftByNegFirstMoment]; ring_nf
  calc dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ dist x.shiftByNegFirstMoment (y.shift (-x.firstMoment)) + dist (y.shift (-x.firstMoment)) y.shiftByNegFirstMoment :=
        dist_triangle _ _ _
    _ = dist x y + |x.firstMoment - y.firstMoment| := by
        rw [L2Filtration.shiftByNegFirstMoment, distIdentity_17, e, dist_comm (y.shift (-x.firstMoment)), distIdentity_14 hm]
    _ ≤ 2 * dist x y := by linarith [subLeDist_2 hm x y]

end L2Filtration
end ArithmeticProofFramework
