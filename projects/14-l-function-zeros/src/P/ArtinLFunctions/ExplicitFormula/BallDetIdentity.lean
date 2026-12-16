module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ContinuousOfDominatedIntervalSumEqTheory

noncomputable def ballDetIdentity (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2

theorem valueNonneg_68 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ ballDetIdentity T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem intervalIntegrableGtCexp {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem cexpIdentity_33 (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem cexpIdentity_29 {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    cexpInProof_4 T (F + H) t = cexpInProof_4 T F t + cexpInProof_4 T H t := by
  unfold cexpInProof_4
  rw [← intervalIntegral.integral_add (intervalIntegrableGtCexp hF t)
    (intervalIntegrableGtCexp hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem continuousCexp_3 {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (cexpInProof_4 T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (intervalIntegrableGtCexp hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (cexpIdentity_33 F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem continuousInProof_69 {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (ballDetIdentity T F) := by
  show Continuous fun t => ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((continuousCexp_3 (hF τ)).norm.pow 2)

theorem addBound_655 {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : ballDetIdentity T (P + Q) t ≤ 2 * ballDetIdentity T P t + 2 * ballDetIdentity T Q t := by
  unfold ballDetIdentity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : cexpInProof_4 T ((P + Q) τ) t = cexpInProof_4 T (P τ) t + cexpInProof_4 T (Q τ) t :=
    cexpIdentity_29 (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (cexpInProof_4 T (P τ) t) (cexpInProof_4 T (Q τ) t)
  have h2 := norm_nonneg (cexpInProof_4 T (P τ) t + cexpInProof_4 T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖cexpInProof_4 T (P τ) t‖ - ‖cexpInProof_4 T (Q τ) t‖)]

theorem starRingEndLeSum (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem measurableExpBound (D : MatrixInProof_3 sh) (k : D.idx) (δ : ℝ) : Measurable (D.expBound k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.polynomialEqEval_2 k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem continuousConjIdentity (D : MatrixInProof_3 sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.conjIdentity T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, cexpInProof_4 T (F (σ * τ)) t * starRingEnd ℂ (cexpInProof_4 T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (continuousCexp_3 (hF _)).mul (Complex.continuous_conj.comp (continuousCexp_3 (hH τ))))

theorem conjIdentityLeCoef (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.conjIdentity T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(ballDetIdentity T F t) * √(ballDetIdentity T H t)) :=
  starRingEndLeSum (fun σ => D.coef σ k) (fun τ => cexpInProof_4 T (F τ) t)
    (fun τ => cexpInProof_4 T (H τ) t)

theorem conjIdentityIdentity_7 (D : MatrixInProof_3 sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.conjIdentity T k (F + P) (F + P) t - D.conjIdentity T k F F t =
      D.conjIdentity T k F P t + D.conjIdentity T k P F t + D.conjIdentity T k P P t := by
  have e : ∀ τ, cexpInProof_4 T ((F + P) τ) t = cexpInProof_4 T (F τ) t + cexpInProof_4 T (P τ) t :=
    fun τ => cexpIdentity_29 (hF τ) (hP τ) t
  simp only [MatrixInProof_3.conjIdentity, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurableGtExpBound (D : MatrixInProof_3 sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.expBound k δ t| * ballDetIdentity T F t :=
  (continuous_abs.measurable.comp (measurableExpBound D k δ)).mul (continuousInProof_69 hF).measurable

theorem eNNRealNeTop (D : MatrixInProof_3 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.eNNReal_4 T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrableGtExpBound_3 (D : MatrixInProof_3 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.eNNReal_4 T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.expBound k δ t| * ballDetIdentity T F t :=
  ⟨(measurableGtExpBound D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _))).2
      (lt_top_iff_ne_top.2 (eNNRealNeTop D h k))⟩

theorem eNNRealEqExpBound (D : MatrixInProof_3 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.eNNReal_4 T δ F ≠ ⊤) :
    (D.eNNReal_4 T δ F).toReal = ∑ k, ∫ t, |D.expBound k δ t| * ballDetIdentity T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => eNNRealNeTop D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _))
    (measurableGtExpBound D k δ hF).aestronglyMeasurable).symm

theorem integrableGtExpBound (D : MatrixInProof_3 sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.eNNReal_4 T δ F ≠ ⊤) :
    Integrable fun t => D.expBound k δ t * (D.conjIdentity T k F F t).re := by
  refine Integrable.mono' ((integrableGtExpBound_3 D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((measurableExpBound D k δ).mul
      (Complex.measurable_re.comp (continuousConjIdentity D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := conjIdentityLeCoef D T k F F t
    rw [Real.mul_self_sqrt (valueNonneg_68 _ _ _)] at h1
    calc |D.expBound k δ t| * |(D.conjIdentity T k F F t).re|
        ≤ |D.expBound k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * ballDetIdentity T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.expBound k δ t| * ballDetIdentity T F t) := by ring

theorem integrableGtExpBound_2 (D : MatrixInProof_3 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hZF : D.eNNReal_4 T δ F ≠ ⊤) (hZP : D.eNNReal_4 T δ P ≠ ⊤) :
    Integrable fun t => |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t)) := by
  refine Integrable.mono' ((integrableGtExpBound_3 D hF hZF k).add (integrableGtExpBound_3 D hP hZP k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (measurableExpBound D k δ)).mul
      ((continuousInProof_69 hF).sqrt.mul (continuousInProof_69 hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))‖ ≤
      |D.expBound k δ t| * ballDetIdentity T F t + |D.expBound k δ t| * ballDetIdentity T P t
    have a := Real.sqrt_nonneg (ballDetIdentity T F t)
    have b := Real.sqrt_nonneg (ballDetIdentity T P t)
    have ha := Real.mul_self_sqrt (valueNonneg_68 T F t)
    have hb := Real.mul_self_sqrt (valueNonneg_68 T P t)
    have hw := abs_nonneg (D.expBound k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(ballDetIdentity T F t) * √(ballDetIdentity T P t) ≤ ballDetIdentity T F t + ballDetIdentity T P t := by
      nlinarith [sq_nonneg (√(ballDetIdentity T F t) - √(ballDetIdentity T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem expBoundLeCoef (D : MatrixInProof_3 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.expBound k δ t * (D.conjIdentity T k (F + P) (F + P) t).re -
        D.expBound k δ t * (D.conjIdentity T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))) +
        |D.expBound k δ t| * ballDetIdentity T P t) := by
  rw [← mul_sub, ← Complex.sub_re, conjIdentityIdentity_7 D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := conjIdentityLeCoef D T k F P t
  have h2 := conjIdentityLeCoef D T k P F t
  have h3 := conjIdentityLeCoef D T k P P t
  have logHeightInProof_11 : √(ballDetIdentity T P t) * √(ballDetIdentity T P t) = ballDetIdentity T P t :=
    Real.mul_self_sqrt (valueNonneg_68 _ _ _)
  have hreImpl : |(D.conjIdentity T k F P t + D.conjIdentity T k P F t + D.conjIdentity T k P P t).re| ≤
      ‖D.conjIdentity T k F P t‖ + ‖D.conjIdentity T k P F t‖ + ‖D.conjIdentity T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.expBound k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(ballDetIdentity T P t) * √(ballDetIdentity T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(ballDetIdentity T P t) * √(ballDetIdentity T P t))) :=
        mul_le_mul_of_nonneg_left (hreImpl.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [logHeightInProof_11]; ring

theorem expBoundBound (D : MatrixInProof_3 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hZF : D.eNNReal_4 T δ F ≠ ⊤) (hZP : D.eNNReal_4 T δ P ≠ ⊤) :
    ∫ t, |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t)) ≤
      √(∫ t, |D.expBound k δ t| * ballDetIdentity T F t) * √(∫ t, |D.expBound k δ t| * ballDetIdentity T P t) := by
  have hLamEqLamSubmodule : ∀ t, 0 ≤ |D.expBound k δ t| * ballDetIdentity T F t :=
    fun t => mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _)
  have instProperSpaceMatrix : ∀ t, 0 ≤ |D.expBound k δ t| * ballDetIdentity T P t :=
    fun t => mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _)
  have hfg : ∀ t, |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t)) =
      √(|D.expBound k δ t| * ballDetIdentity T F t) * √(|D.expBound k δ t| * ballDetIdentity T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))
        = (√|D.expBound k δ t| * √|D.expBound k δ t|) * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.expBound k δ t| * ballDetIdentity T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurableGtExpBound D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrableGtExpBound_3 D hF hZF k).congr (ae_of_all _ fun t => (Real.sq_sqrt (hLamEqLamSubmodule t)).symm)
  have endInProof_4 : MemLp (fun t => √(|D.expBound k δ t| * ballDetIdentity T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurableGtExpBound D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrableGtExpBound_3 D hP hZP k).congr (ae_of_all _ fun t => (Real.sq_sqrt (instProperSpaceMatrix t)).symm)
  have e1 : ∫ t, √(|D.expBound k δ t| * ballDetIdentity T F t) ^ (2 : ℝ) =
      ∫ t, |D.expBound k δ t| * ballDetIdentity T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (hLamEqLamSubmodule t)])
  have e2 : ∫ t, √(|D.expBound k δ t| * ballDetIdentity T P t) ^ (2 : ℝ) =
      ∫ t, |D.expBound k δ t| * ballDetIdentity T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (instProperSpaceMatrix t)])
  calc ∫ t, |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))
      = ∫ t, √(|D.expBound k δ t| * ballDetIdentity T F t) * √(|D.expBound k δ t| * ballDetIdentity T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.expBound k δ t| * ballDetIdentity T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.expBound k δ t| * ballDetIdentity T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF endInProof_4
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end ContinuousOfDominatedIntervalSumEqTheory

open ContinuousOfDominatedIntervalSumEqTheory in
theorem MatrixInProof_3.eNNRealBound_21 (D : MatrixInProof_3 sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.eNNReal_4 T δ (P + Q) ≤ 2 * D.eNNReal_4 T δ P + 2 * D.eNNReal_4 T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurableGtExpBound D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurableGtExpBound D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurableGtExpBound D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.expBound k δ t| * ballDetIdentity T P t := mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _)
    have hz : 0 ≤ |D.expBound k δ t| * ballDetIdentity T Q t := mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (addBound_655 hP hQ t) (abs_nonneg (D.expBound k δ t))
    calc ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.expBound k δ t| * ballDetIdentity T P t) +
            2 * (|D.expBound k δ t| * ballDetIdentity T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.eNNReal_4 T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * ballDetIdentity T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open ContinuousOfDominatedIntervalSumEqTheory in
theorem MatrixInProof_3.coefENNReal (D : MatrixInProof_3 sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hZF : D.eNNReal_4 T δ F ≠ ⊤) (hZP : D.eNNReal_4 T δ P ≠ ⊤) :
    |D.expBoundConjIdentity T δ (F + P) - D.expBoundConjIdentity T δ F| ≤
      D.coefInProof * (2 * √((D.eNNReal_4 T δ F).toReal * (D.eNNReal_4 T δ P).toReal) +
        (D.eNNReal_4 T δ P).toReal) := by
  have hFPImpl : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have hENNRealNeTop_3 : D.eNNReal_4 T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hZF,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hZP⟩) (D.eNNRealBound_21 hF hP)
  have diff : D.expBoundConjIdentity T δ (F + P) - D.expBoundConjIdentity T δ F =
      ∑ k, ∫ t, (D.expBound k δ t * (D.conjIdentity T k (F + P) (F + P) t).re -
        D.expBound k δ t * (D.conjIdentity T k F F t).re) := by
    unfold MatrixInProof_3.expBoundConjIdentity
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrableGtExpBound D k hFPImpl hENNRealNeTop_3) (integrableGtExpBound D k hF hZF)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.expBound k δ t| * ballDetIdentity T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (valueNonneg_68 _ _ _)
  have rBound_10 : ∀ k, ∫ t, |D.expBound k δ t| * ballDetIdentity T F t ≤ (D.eNNReal_4 T δ F).toReal := by
    intro k
    rw [eNNRealEqExpBound D hF hZF]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.expBound k δ t| * ballDetIdentity T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have hAlgebraMapIdentity_139 : ∀ k, ∫ t, |D.expBound k δ t| * ballDetIdentity T P t ≤ (D.eNNReal_4 T δ P).toReal := by
    intro k
    rw [eNNRealEqExpBound D hP hZP]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.expBound k δ t| * ballDetIdentity T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, MatrixInProof_3.coefInProof, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrableGtExpBound_2 D k hF hP hZF hZP
  have hw := integrableGtExpBound_3 D hP hZP k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))) +
        |D.expBound k δ t| * ballDetIdentity T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.expBound k δ t * (D.conjIdentity T k (F + P) (F + P) t).re -
        D.expBound k δ t * (D.conjIdentity T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))) +
            |D.expBound k δ t| * ballDetIdentity T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => expBoundLeCoef D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.expBound k δ t| * (√(ballDetIdentity T F t) * √(ballDetIdentity T P t))) +
            ∫ t, |D.expBound k δ t| * ballDetIdentity T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.eNNReal_4 T δ F).toReal * √(D.eNNReal_4 T δ P).toReal) +
            (D.eNNReal_4 T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (hAlgebraMapIdentity_139 k)) hA
        exact (expBoundBound D k hF hP hZF hZP).trans (mul_le_mul (Real.sqrt_le_sqrt (rBound_10 k))
          (Real.sqrt_le_sqrt (hAlgebraMapIdentity_139 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ArtinLSeries
