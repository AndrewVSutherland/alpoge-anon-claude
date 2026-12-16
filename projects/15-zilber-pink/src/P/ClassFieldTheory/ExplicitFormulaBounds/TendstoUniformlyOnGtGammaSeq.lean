import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare


namespace DeductionImpl
namespace Core
namespace DigammaEulerMascheroniConstantTheory

open Complex Filter Topology MeasureTheory

private lemma powBoundInProof_1549 (x a c σ : ℝ) (hx : 0 < x) (ha : a ≤ σ) (hc : σ ≤ c) :
    x ^ (σ - 1) ≤ x ^ (a - 1) + x ^ (c - 1) := by
  have h1 : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (c - 1) := Real.rpow_nonneg hx.le _
  rcases le_or_gt x 1 with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show a - 1 ≤ σ - 1 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hx1.le (show σ - 1 ≤ c - 1 by linarith)
    linarith

private noncomputable def extendExponentsByZero (n : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 (n : ℝ)) (fun x : ℝ => (1 - x / n) ^ n) x

private lemma measurableExtendExponentsByZero (n : ℕ) : Measurable (extendExponentsByZero n) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private lemma extendExponentsByZeroNonneg (n : ℕ) (x : ℝ) :
    0 ≤ extendExponentsByZero n x ∧ extendExponentsByZero n x ≤ Real.exp (-x) := by
  unfold extendExponentsByZero
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · rw [Set.indicator_of_mem h]
    have hn : (0 : ℝ) < n := lt_of_lt_of_le h.1 h.2
    refine ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.2 hn.le)) _, ?_⟩
    exact Real.one_sub_div_pow_le_exp_neg h.2
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private lemma tendstoGtExtendExponentsByZero (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => extendExponentsByZero n x) atTop (𝓝 (Real.exp (-x))) := by
  apply Tendsto.congr'
  · change ∀ᶠ n : ℕ in atTop, (1 - x / n) ^ n = extendExponentsByZero n x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Nat.ceil_le] at hn
    unfold extendExponentsByZero
    rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 (n : ℝ) from ⟨hx, hn⟩)]
  · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
    ext1 n
    rw [neg_div, ← sub_eq_add_neg]

private noncomputable def ioiExtendExponentsByZero (a c : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), |extendExponentsByZero n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))

private lemma integrableOnGtExp_8 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1))) (Set.Ioi 0) := by
  have := (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hc)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

private lemma integrableOnGtExtendExponentsBy (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun x : ℝ => |extendExponentsByZero n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
      (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOnGtExp_8 a c ha hc) ?_ ?_
  · exact ((((measurableExtendExponentsByZero n).sub (by fun_prop)).abs).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := extendExponentsByZeroNonneg n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith

private lemma tendstoAtTop_19 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (ioiExtendExponentsByZero a c) atTop (𝓝 0) := by
  have key := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n x => |extendExponentsByZero n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
    (f := fun _ => (0 : ℝ))
    (fun x => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1)))
    (fun n => (integrableOnGtExtendExponentsBy a c ha hc n).1) (integrableOnGtExp_8 a c ha hc) ?_ ?_
  · show Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ),
        |extendExponentsByZero n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))) atTop (𝓝 0)
    simpa using key
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := extendExponentsByZeroNonneg n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    have h := ((tendstoGtExtendExponentsByZero x hx').sub_const (Real.exp (-x))).abs.mul_const
      (x ^ (a - 1) + x ^ (c - 1))
    simpa using h

private lemma gammaSeqEqIoi (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : n ≠ 0) :
    GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), ((extendExponentsByZero n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  have hI := MeasureTheory.integral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ => ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (s - 1))
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) n))
  rw [Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self] at hI
  rw [← hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold extendExponentsByZero
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · simp only [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma gammaBound_10 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (s : ℂ)
    (hsa : a ≤ s.re) (hscImpl : s.re ≤ c) (n : ℕ) (hn : n ≠ 0) :
    ‖Gamma s - GammaSeq s n‖ ≤ ioiExtendExponentsByZero a c n := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hG : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := Complex.GammaIntegral_convergent hs
  have hcp : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable
  have hT : IntegrableOn (fun x : ℝ => ((extendExponentsByZero n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
    refine Integrable.mono' (Real.GammaIntegral_convergent hs) ?_ ?_
    · exact ((Complex.measurable_ofReal.comp (measurableExtendExponentsByZero n)).aestronglyMeasurable).mul hcp
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx' : (0 : ℝ) < x := hx
      obtain ⟨h0, h1⟩ := extendExponentsByZeroNonneg n x
      rw [norm_mul, Complex.norm_of_nonneg h0, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
      gcongr
  rw [Gamma_eq_integral hs, GammaIntegral, gammaSeqEqIoi s hs n hn,
    ← integral_sub hG hT]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
    (integrableOnGtExtendExponentsBy a c ha hc n) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx' : (0 : ℝ) < x := hx
  have e : ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) - ((extendExponentsByZero n x : ℝ) : ℂ) *
      (x : ℂ) ^ (s - 1) = ((Real.exp (-x) - extendExponentsByZero n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
  gcongr
  exact powBoundInProof_1549 x a c s.re hx' hsa hscImpl

theorem tendstoUniformlyOnGtGammaSeq (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun n : ℕ => fun s : ℂ => GammaSeq s n) Gamma atTop
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
  have hc : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hE := (tendstoAtTop_19 a (max a b) ha hc).eventually (gt_mem_nhds hε)
  filter_upwards [hE, eventually_ne_atTop 0] with n hn hn0Impl s hs
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    (gammaBound_10 a (max a b) ha hc s hs.1 (hs.2.trans (le_max_right a b)) n hn0Impl) hn

end DigammaEulerMascheroniConstantTheory
end Core
end DeductionImpl
