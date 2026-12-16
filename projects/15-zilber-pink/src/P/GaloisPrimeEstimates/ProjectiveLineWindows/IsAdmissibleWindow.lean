module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (WeightedProjectiveModel IsBoundedWeight PrimeFieldClosure onePointZMod_5 FpSpace onePointZMod_10)
export _root_.ArithmeticProofFramework.ResidueGeometry (mulIdentity_116 cardInProof_21 e fibZMod onePointZMod_9 logMeasure)
export _root_.ArithmeticProofFramework.ResidueGeometry (existsMatrixTrace)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (B a succCondition m)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
export _root_.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight (const idImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory (monoIcoEq SignIdentityWittVectorCondition EvalBoundThreeData algebraMapIdentity cardIdentity_4 aevalIdentity_3)
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory (mulEqSubringIdentity cardIdentity_12 toNNRealIdentity_3 onePointZMod_23 iciBound completionIdentityGt)
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory (realUniv completionIdentity completionIdentityEqZero_2 completionIdentityEqZero aevalIdentityIdentity_14 hom)
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory (linearIndependentZMod_5 natDegreeNeEval cardInProof_22 cardCompletionIdentity mulBoundInProof_43 zModDistinct)
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory (logPos)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition (fieldEqAdd integrableGt_4 fieldEqZero fieldEqIntegral)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData
export _root_.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData (indicatorIdentity_6 valueEqZero_83 measurableRealToNNRealContinuous)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def hiEnd (η l : ℝ) : ℝ := l * (1 + η / 2)

def windowMass (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def window (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hiEnd η l)

def aevalIdentity_4 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def hiEndNNReal (η l : ℝ) : ℝ≥0 := (hiEnd η l).toNNReal

def windowTent (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hiEnd η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (window η l).indicator 1

structure IsAdmissibleWindow (p : ℕ) (η l : ℝ) : Prop where
  seven_le : 7 ≤ p
  eta_pos : 0 < η
  eta_lt : η < 1 / 4
  one_le_lo : 1 ≤ lo η l
  hip : hiEnd η l ≤ p

theorem IsAdmissibleWindow.expLeY {p : ℕ} {η l : ℝ} (h : IsAdmissibleWindow p η l) : 1 ≤ l := by
  have h1 := h.one_le_lo
  have := h.eta_pos
  have := h.eta_lt
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem IsAdmissibleWindow.baseUnfold {p : ℕ} {η l : ℝ} (baseInProof : 7 ≤ p) (hValuePos_3 : 0 < η) (hLtInProof : η < 1 / 4) (l2Impl : 2 ≤ l)
    (lp : 2 * l ≤ p) : IsAdmissibleWindow p η l where
  seven_le := baseInProof
  eta_pos := hValuePos_3
  eta_lt := hLtInProof
  one_le_lo := by unfold lo; nlinarith
  hip := by unfold hiEnd; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem IsAdmissibleWindow.icoInclusion {η l : ℝ} (h : IsAdmissibleWindow p η l) : window η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.one_le_lo.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem IsAdmissibleWindow.valuePos_9 {η l : ℝ} (h : IsAdmissibleWindow p η l) : 0 < lo η l ∧ lo η l ≤ hiEnd η l := by
  have := h.eta_pos; have := h.eta_lt; have := h.expLeY; simp only [lo, hiEnd]; constructor <;> nlinarith

theorem indicatorBase_2 (η l : ℝ) : IsBoundedWeight p (windowIndicator η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]

theorem unfoldFunProp (η l : ℝ) : IsBoundedWeight p (windowTent η l) := by
  have hc : Continuous (windowTent η l) := by unfold windowTent; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem indicatorBaseEqIndicator {η l : ℝ} (μ : ℝ) :
    ((windowIndicator η l μ : NNReal) : ℝ) = (window η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]

private theorem indicatorEqIntegral {η l : ℝ} (h : IsAdmissibleWindow p η l) (f : ℝ → ℝ) :
    ∫ μ, (window η l).indicator f μ ∂logMeasure p = ∫ μ in lo η l..hiEnd η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.valuePos_9
  rw [window, integral_indicator measurableSet_Ioo, logMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (hiEnd η l) ⊆ Set.Ico 1 (p : ℝ) from h.icoInclusion),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem IsAdmissibleWindow.indicatorBaseIdentity {η l : ℝ} (h : IsAdmissibleWindow p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logMeasure p = windowMass η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logMeasure p = hiEnd η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p = (hiEnd η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.valuePos_9
  have hIntegrableOnGtRexp : ∀ n : ℕ, (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (window η l).indicator (· ^ n) := by
    intro n; funext μ; rw [indicatorBaseEqIndicator]; by_cases hμ : μ ∈ window η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (hiEnd η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hIntegrableOnGtRexp 0; simp only [pow_zero, one_mul] at h0
    rw [h0, indicatorEqIntegral h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), windowMass, lo, hiEnd,
      mul_div_mul_left _ _ (by linarith [h.expLeY] : l ≠ 0)]
  · have h1 := hIntegrableOnGtRexp 1; simp only [pow_one] at h1
    rw [h1, indicatorEqIntegral h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [hIntegrableOnGtRexp 2, indicatorEqIntegral h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem IsAdmissibleWindow.memLowLe {η l : ℝ} (h : IsAdmissibleWindow p η l) (μ : ℝ) :
    (windowTent η l μ : ℝ) ≤ η * l / 2 ∧ (0 < windowTent η l μ ↔ μ ∈ window η l) := by
  have := h.eta_pos; have := h.expLeY
  refine ⟨?_, ?_⟩
  · rw [windowTent, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (hiEnd η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (hiEnd η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, hiEnd] at h1 h2 ⊢
    linarith
  · simp only [windowTent, Real.toNNReal_pos, lt_min_iff, window, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem IsAdmissibleWindow.expBound_2 {η l : ℝ} (h : IsAdmissibleWindow p η l) : η / 2 ≤ windowMass η ∧ windowMass η ≤ η ∧ Real.exp
    (windowMass η) ≤ 1 + η := by
  have := h.eta_pos; have := h.eta_lt
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [windowMass, Real.exp_log hx0]; linarith

private theorem expBound_45 {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem IsAdmissibleWindow.maxLePow {η l : ℝ} (h : IsAdmissibleWindow p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in window η l, (max (l - ρ * windowTent η l μ) 0) ^ 2 ∂logMeasure p ≤ l ^ 2 / ρ := by
  have := h.eta_pos; have := h.eta_lt; have := h.expLeY
  obtain ⟨hlo, hle⟩ := h.valuePos_9
  have kInProof : 0 < ρ := by linarith
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hexpImpl : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have hptImpl : ∀ μ ∈ Set.Icc (lo η l) (hiEnd η l), μ⁻¹ * (max (l - ρ * windowTent η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (hiEnd η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (windowTent η l μ : ℝ) = min (hiEnd η l - μ) (2 * μ - 2 * lo η l) := by
      rw [windowTent, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * windowTent η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (hiEnd η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (hiEnd η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (hiEnd η l - μ)) 0)]
    have e1 := hexpImpl (2 * (μ - lo η l)) (by linarith)
    have e2 := hexpImpl (hiEnd η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (windowTent η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (windowTent η l) := by unfold windowTent; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (window η l) from measurableSet_Ioo),
    indicatorEqIntegral h]
  calc ∫ μ in lo η l..hiEnd η l, μ⁻¹ * (max (l - ρ * windowTent η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..hiEnd η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (hiEnd η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact hptImpl
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..hiEnd η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..hiEnd η l, Real.exp (-(c * (hiEnd η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (expBound_45 (by positivity)).1
        · exact (expBound_45 hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open OnePointMeasurableRealToNNRealTheory

private theorem completionIdentityIdentity_7 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (completionIdentity N s t ω) = g (onePointZMod_10 N ω) := by
  obtain ⟨h1, h2⟩ := OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero_2 N s (existsMatrixTrace N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (existsMatrixTrace N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem completionIdentityIdentity_8 (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    onePointZMod_23 (hom (algebraMapIdentity N) γ μ) (fun t => hom (completionIdentity N s t) γ μ) =
      onePointZMod_23 (hom (algebraMapIdentity N) γ μ) (fun t => hom (completionIdentity N s' t) γ μ) := by
  simp only [onePointZMod_23]
  congr 1
  have key := fun s₀ => completionIdentityIdentity_7 N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (algebraMapIdentity N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem IsAdmissibleWindow.mulBoundInProof_219 {η l : ℝ} (h : IsAdmissibleWindow p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (subInProof : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * onePointZMod_10 (onePointZMod_5 p) ω ≤ 4 * lo η l - 3 * l := by
  have baseInProof := h.seven_le
  have hValuePos_3 := h.eta_pos
  have hLtInProof := h.eta_lt
  have hOneBound_8 := h.one_le_lo
  have hip := h.hip
  have logIdentity_22 : lo η l = l * (1 - η / 4) := rfl
  have expIdentity_21 : hiEnd η l = l * (1 + η / 2) := rfl
  have hBaseIdentity_9 : (7 : ℝ) ≤ p := by exact_mod_cast baseInProof
  have μ1 := hμ.1
  have hOnePoint_5 := hμ.2
  have l1 : 1 ≤ l := by
    rw [logIdentity_22] at hOneBound_8
    by_contra c
    push_neg at c
    nlinarith
  have hSubringIdentityDistinct : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [expIdentity_21] at hip; nlinarith
  have d0 := (onePointZMod_10 (onePointZMod_5 p) ω).coe_nonneg
  have hMulEqBy_63 : 5 * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) ≤ 3 * ω → μ * onePointZMod_10 (onePointZMod_5 p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * onePointZMod_10 (onePointZMod_5 p) ω) ≤ 3 * l := by nlinarith
    rw [logIdentity_22]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (onePointZMod_10 (onePointZMod_5 p) ((p : ℝ≥0) * ν) : ℝ) = p * onePointZMod_10 (onePointZMod_5 p) ν := by
    intro ν
    have e : onePointZMod_10 (onePointZMod_5 p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * onePointZMod_10 (onePointZMod_5 p) ν := (mulIdentity_116 (onePointZMod_5 p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact hMulEqBy_63 (OnePointMeasurableRealToNNRealTheory.mulBoundInProof_43 baseInProof a.1 a.2 subInProof)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases hMulStrictBound_4 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (OnePointMeasurableRealToNNRealTheory.logPos baseInProof hMulStrictBound_4.1 hMulStrictBound_4.2 (6 : ZMod p)).1
      have hMulEqBy_75 : (p : ℝ) * onePointZMod_10 (onePointZMod_5 p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * onePointZMod_10 (onePointZMod_5 p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left hMulEqBy_75 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * onePointZMod_10 (onePointZMod_5 p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * onePointZMod_10 (onePointZMod_5 p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := OnePointMeasurableRealToNNRealTheory.mulBoundInProof_43 baseInProof (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) hMulStrictBound_4
      rw [e, hν] at h5
      apply hMulEqBy_63
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with hMaxSqrtIdentity
    have hMulEqMulDivCancel_2 : (p : ℝ≥0) * ν = ω := by rw [hMaxSqrtIdentity]; exact mul_div_cancel₀ ω hp0.ne'
    have hMulEqNNReal : (p : ℝ) * ν = ω := by rw [← hMulEqMulDivCancel_2, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [hMulEqMulDivCancel_2] at e
    by_cases hMulStrictBound_4 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (OnePointMeasurableRealToNNRealTheory.logPos baseInProof hMulStrictBound_4.1 hMulStrictBound_4.2 (6 : ZMod p)).1
      have le2Impl : (onePointZMod_10 (onePointZMod_5 p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * onePointZMod_10 (onePointZMod_5 p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (onePointZMod_10 (onePointZMod_5 p) ν : ℝ)) = (μ * p) * onePointZMod_10 (onePointZMod_5 p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left le2Impl (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [hMulEqNNReal, hω]
      rw [logIdentity_22]
      rw [expIdentity_21] at hip
      nlinarith
    · have h5 := OnePointMeasurableRealToNNRealTheory.mulBoundInProof_43 baseInProof (ω := ν) (by nlinarith) (by nlinarith) hMulStrictBound_4
      apply hMulEqBy_63
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem toNNRealIdentity {η l : ℝ} (hP : IsAdmissibleWindow p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ +
        hom (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ aevalIdentity_4 η l ∧
      hom (algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ +
          hom (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - aevalIdentity_4 η l =
        windowTent η l μ ∧
      ((hom (algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ +
          hom (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ +
          hom (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have hValueNonneg_41 := hP.seven_le
  have hValueNonneg_21 := hP.eta_pos
  have hLe_72 := hP.eta_lt
  have hl1Impl := hP.expLeY
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with expInProof_161
  have hw : μ * (ω : ℝ) = l := by
    rw [expInProof_161, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - onePointZMod_10 (onePointZMod_5 p) ω) / 2) := by
    rw [OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 hμ0.le, OnePointMeasurableRealToNNRealTheory.cardIdentity_12, OnePointMeasurableRealToNNRealTheory.cardIdentity_4 hValueNonneg_41]
    push_cast
    rfl
  have hg : ∀ u, (hom (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * completionIdentity (onePointZMod_5 p) (OnePoint.some 6) u ω := fun _ => OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 hμ0.le
  have hab : (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 2) ω = onePointZMod_10 (onePointZMod_5 p) ω := by
    exact_mod_cast (OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero hValueNonneg_41 ω).1
  have hθ : ((aevalIdentity_4 η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have hMulIdentity_66 : l * η ≤ l / 4 := by nlinarith
  have hD0 := (onePointZMod_10 (onePointZMod_5 p) ω).2
  have ha0 := (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have hb0Impl := (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have hMulEqLeMulOfPosLeft : 0 ≤ μ * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have arithmeticEffectiveForm_60 : μ * (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * onePointZMod_10 (onePointZMod_5 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have hABound_4 : μ * (completionIdentity (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * onePointZMod_10 (onePointZMod_5 p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, windowTent, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, hiEnd, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases hIcoInclusion : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, hGenIdentity⟩ := OnePointMeasurableRealToNNRealTheory.logPos hValueNonneg_41 hIcoInclusion.1 hIcoInclusion.2 (OnePoint.some 6)
    obtain ⟨hExpIdentity_16, hLogIdentity_14⟩ := OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero_2 (onePointZMod_5 p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => hGenIdentity
    have hE : μ * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [hExpIdentity_16, hLogIdentity_14 _ (OnePointMeasurableRealToNNRealTheory.zModDistinct hValueNonneg_41).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using IsAdmissibleWindow.mulBoundInProof_219 hP hμ hw hIcoInclusion
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp hIcoInclusion with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem completionIdentityIdentity_3 {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (finsuppSingle_53 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (algebraMapIdentity N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (completionIdentity N s u) γ μ = 0) ∧
      hom (algebraMapIdentity N) γ μ + hom (completionIdentity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.valueEqZero_83 (OnePointMeasurableRealToNNRealTheory.cardInProof_22 N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.valueEqZero_83 (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity N s u) h0, ?_⟩
    simp [hb, h0, OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.valueEqZero_83 (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity N s s) h0]
  obtain ⟨hlowImpl, hAddBound_17⟩ := finsuppSingle_53.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact hlowImpl
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact hAddBound_17) (by positivity)
  obtain ⟨hd, hGenIdentity⟩ := cardInProof_21 N _ h1 h2
  obtain ⟨hgs, hgu⟩ := OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero_2 N s s fun h => by rw [hGenIdentity h]; rfl
  have hle : onePointZMod_10 N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : algebraMapIdentity N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [algebraMapIdentity, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have realInProof_88 : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub realInProof_88, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace WeightedProjectiveModel
open _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {d d' : FpSpace p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)

include hd hγ

theorem indicatorIdentityIdentity (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.SuccCondition (y v)) (s) :
    fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v) ⊞₂ y v) s = fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s
        ⊞₂ fibZMod p N y s ∧
    conePairing (fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s) (fibZMod p N y s) = 0 := by
  obtain ⟨B', -, hLeadDistinct, hlinImpl⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  have hy' : ∀ v ∈ N, B'.SuccCondition (y v) := fun v hvImpl => hLeadDistinct _ (hy v hvImpl)
  simp only [hlinImpl γ hγ]
  refine ⟨OnePointMeasurableRealToNNRealTheory.realUniv B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ]
  · rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, RadialMetricAction.matrixIdentity]
    exact OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition.fieldEqZero B' (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N s hγ)
      ((WeightedProjectiveModel.succCondition B').fib N y s hy')

theorem addIdentity_82 {γ' : ℝ → ℝ≥0} (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    fibZMod p N (fun v => B.F (γ + γ') (onePointZMod_9 p d d' v)) s =
      fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s ⊞₂ fibZMod p N
          (fun v => B.F γ' (onePointZMod_9 p d d' v)) s := by
  obtain ⟨B', -, -, hlinImpl⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  simp only [hlinImpl _ hγ, hlinImpl _ hγ', hlinImpl _ (hγ.add hγ')]
  rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ',
    OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s (hγ.add hγ')]
  exact OnePointMeasurableRealToNNRealTheory.mulEqSubringIdentity B' N s hγ hγ' h0

theorem cardIdentity_11 (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (onePointZMod_9 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (onePointZMod_9 p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    completionIdentityIdentity_3 N s hμ.1 (h μ hμ)
  have periodPair := OnePointMeasurableRealToNNRealTheory.linearIndependentZMod_5 (p := p) hst
  have hbase := OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous (OnePointMeasurableRealToNNRealTheory.cardInProof_22 N) hγ
  have hMatrixBound := fun u =>
    OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity N s u) hγ
  have hk : IsBoundedWeight p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).intermediateFieldGt measurable_real_toNNReal
  have hi1 : IsBoundedWeight p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    IsBoundedWeight.idImpl.indicatorInProof ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (onePointZMod_9 p d d' v)) = OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B' γ from funext (hB' γ hγ),
    OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentity_3,
    OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition.fieldEqAdd B' (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine OnePointMeasurableRealToNNRealTheory.monoIcoEq B' (hbase.add (hMatrixBound s)) (hk)
      (periodPair.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine OnePointMeasurableRealToNNRealTheory.monoIcoEq B' (hbase.add (hMatrixBound t)) (hi1)
      (periodPair.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end WeightedProjectiveModel

theorem powEqIntegral_2 (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsBoundedWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsBoundedWeight p γ → ∀ s, radius (fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => OnePointMeasurableRealToNNRealTheory.onePointZMod_23 (OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.algebraMapIdentity N) (fun _ => τ) μ)
    (fun t => OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.completionIdentity N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [onePointZMod_23, (cardInProof_22 N).valueEqZero_83 (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (cardCompletionIdentity N OnePoint.infty t).valueEqZero_83 (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition.integrableGt_4 (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, hlinImpl⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
    simp only [hlinImpl γ hγ]
    rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentity_3,
      OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition.fieldEqIntegral B' (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => completionIdentityIdentity_8 N s OnePoint.infty γ μ)

theorem icoEqIndicator {η l : ℝ} (h : IsAdmissibleWindow p η l) : ∃ primeInProof_36 primeInProof_37 : ℝ → ℝ≥0, IsBoundedWeight p primeInProof_36
    ∧ IsBoundedWeight p primeInProof_37 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, primeInProof_37 μ ≤ aevalIdentity_4 η l ∧ primeInProof_36 μ - aevalIdentity_4 η l = windowTent η l μ ∧
        (primeInProof_36 μ + primeInProof_37 μ : ℝ) = 3 * l) ∧
    ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        fibZMod p (onePointZMod_5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (onePointZMod_9 p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator primeInProof_36) (onePointZMod_9 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator primeInProof_37)
              (onePointZMod_9 p d d' (2 : ZMod p)) := by
  have hValueNonneg_41 := h.seven_le
  have hb := OnePointMeasurableRealToNNRealTheory.cardInProof_22 (onePointZMod_5 p)
  have hg := OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity (onePointZMod_5 p) (OnePoint.some 6)
  have hc := IsBoundedWeight.const (p := p) l.toNNReal
  have hMulDivisibility := (OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous hb hc).add
    (OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous (hg (OnePoint.some 6)) hc)
  have hp2 := (OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous hb hc).add
    (OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.measurableRealToNNRealContinuous (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, hMulDivisibility, hp2, fun μ hμ => toNNRealIdentity h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, hlinImpl⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  have hcSImpl := hc.indicatorInProof hS
  simp only [hlinImpl _ hcSImpl, hlinImpl _ (hMulDivisibility.indicatorInProof hS), hlinImpl _ (hp2.indicatorInProof hS)]
  rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' _ _ hcSImpl, OnePointMeasurableRealToNNRealTheory.aevalIdentity_3, OnePointMeasurableRealToNNRealTheory.SignIdentityWittVectorCondition.fieldEqAdd B'
    (OnePointMeasurableRealToNNRealTheory.completionIdentityGt _ _ hcSImpl) (OnePointMeasurableRealToNNRealTheory.zModDistinct hValueNonneg_41) fun u h6Impl h2 μ _ => by
      simp only [OnePointMeasurableRealToNNRealTheory.hom, ((OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero hValueNonneg_41 _).2 u h6Impl h2), mul_zero]]
  simp only [OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.indicatorIdentity_6 hb, OnePointMeasurableRealToNNRealTheory.EvalBoundThreeData.indicatorIdentity_6 (hg _),
    Set.indicator_add']

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
