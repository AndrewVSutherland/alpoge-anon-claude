module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [CompleteRankLattice L]

theorem isProbabilityMeasureInProof (hm : totalRank L = 1) (x : L2Filtration L) : IsProbabilityMeasure x.rankMeasure := by
  refine ⟨?_⟩
  have h := L2Filtration.rankMeasure_univ x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem mBound_13 (hm : totalRank L = 1) {x : L2Filtration L} {M : ℝ} (h : StepCondition x M) :
    ∀ᵐ t ∂x.rankMeasure, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have hIioIdentity_2 : x.rankMeasure (Set.Iio (-M)) = 0 := by
    have e := L2Filtration.realEqStep_2 x (-M)
    rw [hlo, show val (⊤ : L) = totalRank L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have hIciIdentity : ∀ a > M, x.rankMeasure (Set.Ici a) = 0 := by
    intro a ha
    have e := L2Filtration.rankMeasure_Ici_eq_val_step x a
    rw [hhi a ha, CompleteRankLattice.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have hIntegrableOnIdentity_2 : x.rankMeasure (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => hIciIdentity _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null hIioIdentity_2 hIntegrableOnIdentity_2)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem integralIdentity_28 (x : L2Filtration L) : ∫ t, t ∂x.rankMeasure = x.firstMoment := by
  rw [L2Filtration.measureIdentity_7 x x, ← L2Filtration.map_fst_jointRankMeasure x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem distLeExp (hm : totalRank L = 1) {x : L2Filtration L} {M s K : ℝ} (hM : StepCondition x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.rankMeasure ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.rankMeasure ≤ K) (T : ℝ≥0) :
    dist x (x.truncate T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := isProbabilityMeasureInProof hm x
  have hbdImpl := mBound_13 hm hM
  rw [L2Filtration.distEqMax]
  have hT : (0 : ℝ) ≤ T := T.2
  have hie : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.rankMeasure := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [hbdImpl] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.rankMeasure :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [hbdImpl] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have hkeyImpl : ∀ᵐ a ∂x.rankMeasure, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [hbdImpl] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.rankMeasure
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.rankMeasure :=
          integral_mono_ae hL (((hie s).add (hie (-s))).const_mul _) hkeyImpl
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.rankMeasure + ∫ a, Real.exp (-s * a) ∂x.rankMeasure) := by
          rw [integral_const_mul, integral_add (hie s) (hie (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end ArtinLSeries.PairwiseDisjointTheory
