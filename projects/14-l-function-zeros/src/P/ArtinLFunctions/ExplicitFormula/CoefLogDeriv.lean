module

public import P.ArtinLFunctions.ExplicitFormula.CardCoef
public import P.ArtinLFunctions.ExplicitFormula.AddIdentity
public import P.ArtinLFunctions.ExplicitFormula.FinitePlaceLeLog
public import P.ArtinLFunctions.ExplicitFormula.IntegralIdentity2
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ArtinLSeries.MonoNormSqAddMulITheory

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def coefLogDeriv (D : MatrixInProof_3 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * artinLSeries_17 ξ h s +
    dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem logLeAdd_39 (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem normLePow_66 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖artinLSeries_17 ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have hAevalDistinct_3 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have hExp : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := normBoundInProof_19 hξ hh (s := s) (by linarith)
  have hM0Impl : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hprodImpl : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn hExp (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact hprodImpl
  have hden0Impl : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖artinLSeries_17 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) hden0Impl hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem differentiableOnStrictBound_3 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have hz1Impl : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (artinLSeries_17 ξ h) z := differentiableAtInProof_4 hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => artinLSeries_17 ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact hz1Impl)
  exact (h1.sub h2).differentiableWithinAt

theorem dslopeBound {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ intermediateFieldInProof_6 : ℝ, 0 ≤ intermediateFieldInProof_6 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        intermediateFieldInProof_6 / (1 + |s.im|) ^ 2 := by
  have hd := differentiableOnStrictBound_3 hξ hh
  have irrationalInProof : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨coreInProof_2, hMc⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono irrationalInProof)
  obtain ⟨submoduleSubmonoidEnd, hAevalGt_2⟩ : ∃ submoduleSubmonoidEnd : ℝ, submoduleSubmonoidEnd = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have hValueNonneg_152 : 0 ≤ submoduleSubmonoidEnd := by
    rw [hAevalGt_2]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, ht1Impl⟩ : ∃ t1 : ℝ, t1 = ‖artinLSeries_17 ξ h 1‖ := ⟨_, rfl⟩
  have hLeTransIdentity_27 : 0 ≤ t1 := by rw [ht1Impl]; exact norm_nonneg _
  have hCoreNonneg := abs_nonneg coreInProof_2
  refine ⟨9 * |coreInProof_2| + 3 / 2 * (submoduleSubmonoidEnd + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := hMc s hmem
    have hPowEqPowNonneg_6 : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have h9Impl : |coreInProof_2| ≤ 9 * |coreInProof_2| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hPowEqPowNonneg_6 hCoreNonneg]
    calc _ ≤ |coreInProof_2| := hb.trans (le_abs_self _)
      _ ≤ 9 * |coreInProof_2| / (1 + |s.im|) ^ 2 := h9Impl
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : artinLSeries_17 ξ h 1 - artinLSeries_17 ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have hExp : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hExp
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖artinLSeries_17 ξ h s‖ ≤ submoduleSubmonoidEnd / (1 + |s.im|) := by
      refine (normLePow_66 hξ hh h0 h1).trans ?_
      rw [← hAevalGt_2]
      exact div_le_div_of_nonneg_left hValueNonneg_152 hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖artinLSeries_17 ξ h s - artinLSeries_17 ξ h 1 * (2 / (s + 1))‖ ≤ (submoduleSubmonoidEnd + 4 * t1) / (1 + |s.im|) := by
      calc ‖artinLSeries_17 ξ h s - artinLSeries_17 ξ h 1 * (2 / (s + 1))‖
          ≤ ‖artinLSeries_17 ξ h s‖ + ‖artinLSeries_17 ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ submoduleSubmonoidEnd / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← ht1Impl]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 hLeTransIdentity_27)
        _ = (submoduleSubmonoidEnd + 4 * t1) / (1 + |s.im|) := by ring
    have hsmImpl : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have hq0Impl : 0 ≤ (submoduleSubmonoidEnd + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖artinLSeries_17 ξ h s - artinLSeries_17 ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((submoduleSubmonoidEnd + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left hq0Impl (by positivity) hsmImpl)
      _ = 3 / 2 * (submoduleSubmonoidEnd + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem differentiableAtInProof_20 (D : MatrixInProof_3 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (coefLogDeriv D σ ξ h) z := by
  have hz0Impl : 0 < z.re := by linarith
  have hLdNonneg : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have hNeInProof : D.fn k z ≠ 0 := D.hValueNeZero_4 k z hz
    exact (((D.polynomialEqEval_2 k).analyticAt z).deriv.differentiableAt).div ((D.polynomialEqEval_2 k) z) hNeInProof
  have htzImpl : DifferentiableAt ℂ (artinLSeries_17 ξ h) z := differentiableAtInProof_4 hξ hh hz0Impl
  have hDistStrictBound := (differentiableOnStrictBound_3 hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from hz0Impl))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * artinLSeries_17 ξ h s +
    dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem normBoundInProof_233 (D : MatrixInProof_3 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖coefLogDeriv D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨IsDomainHenselianLocalRingCondition, -, extInProof_5⟩ := D.finitePlaceLeLog
  obtain ⟨intermediateFieldInProof_6, hIntermediateFieldDslopeBound, hIntermediateFieldNonneg⟩ := dslopeBound hξ hh
  obtain ⟨submoduleSubmonoidEnd, hAevalGt_2⟩ : ∃ submoduleSubmonoidEnd : ℝ, submoduleSubmonoidEnd = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have hSumNonnegIdentity_4 : 0 ≤ Cc := by rw [hCc]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨Cc * 40 * |IsDomainHenselianLocalRingCondition| * submoduleSubmonoidEnd + intermediateFieldInProof_6, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have differentiableOnEqExp := logLeAdd_39 s.im
  have hLdNonneg : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |IsDomainHenselianLocalRingCondition| * √(1 + |s.im|) := by
    intro k
    have hk := extInProof_5 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : IsDomainHenselianLocalRingCondition * Real.log (2 + |s.im|) / (1 / 10) = 10 * (IsDomainHenselianLocalRingCondition * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self IsDomainHenselianLocalRingCondition)) hLogNonneg,
      mul_nonneg (abs_nonneg IsDomainHenselianLocalRingCondition) (sub_nonneg.2 differentiableOnEqExp)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ Cc * (40 * |IsDomainHenselianLocalRingCondition| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hCc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hLdNonneg k) (norm_nonneg _)
  have htm : ‖artinLSeries_17 ξ h s‖ ≤ submoduleSubmonoidEnd / (1 + |s.im|) ^ 2 := by
    rw [hAevalGt_2]
    exact normLePow_66 hξ hh h0 h1
  have hCoefBound : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * artinLSeries_17 ξ h s‖ ≤
      Cc * 40 * |IsDomainHenselianLocalRingCondition| * submoduleSubmonoidEnd * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ Cc * (40 * |IsDomainHenselianLocalRingCondition| * √(1 + |s.im|)) * (submoduleSubmonoidEnd / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg hSumNonnegIdentity_4 (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have hsq1 : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have hPowIdentity_866 : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have hIntermediateFieldEqBy_12 : intermediateFieldInProof_6 / (1 + |s.im|) ^ 2 ≤ intermediateFieldInProof_6 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hIntermediateFieldDslopeBound hsq1) (by positivity)
  calc ‖coefLogDeriv D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * artinLSeries_17 ξ h s‖ +
          ‖dslope (fun z => artinLSeries_17 ξ h z - artinLSeries_17 ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ Cc * 40 * |IsDomainHenselianLocalRingCondition| * submoduleSubmonoidEnd * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + intermediateFieldInProof_6 / (1 + |s.im|) ^ 2 :=
        add_le_add hCoefBound (hcard.trans (hIntermediateFieldNonneg s h0 h1))
    _ ≤ (Cc * 40 * |IsDomainHenselianLocalRingCondition| * submoduleSubmonoidEnd + intermediateFieldInProof_6) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (Cc * 40 * |IsDomainHenselianLocalRingCondition| * submoduleSubmonoidEnd + intermediateFieldInProof_6) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [hPowIdentity_866]

theorem integrableEqIntegral (D : MatrixInProof_3 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => coefLogDeriv D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => coefLogDeriv D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, coefLogDeriv D σ ξ h (2 + t * I) = ∫ t : ℝ, coefLogDeriv D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := normBoundInProof_233 D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (coefLogDeriv D σ ξ h) z :=
    fun z h0 _ => differentiableAtInProof_20 D σ hξ hh (by linarith)
  have hbd0 : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖coefLogDeriv D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have hreImpl : ((x : ℂ) + y * I).re = x := by simp
    have himImpl : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [hreImpl]; exact hx0) (by rw [hreImpl]; exact hx1)
    rwa [himImpl] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => coefLogDeriv D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hreImpl : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [hreImpl]; exact hx0) (by rw [hreImpl]; exact hx1)
    exact ContinuousAt.comp (g := coefLogDeriv D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => coefLogDeriv D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact hbd0 x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := EVariationOnBoundedVariationOnTheory.integralIdentity_20 (f := coefLogDeriv D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => hbd0 x y h0 h1)
  have i2Impl := hint 2 (by norm_num) le_rfl
  have hLeRflIdentity_37 := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key i2Impl hLeRflIdentity_37
  exact ⟨i2Impl, hLeRflIdentity_37, key.symm⟩

end ArtinLSeries.MonoNormSqAddMulITheory
