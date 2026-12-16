module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory.NormExpIMulOfRealSubOneLeMonoFunTheory

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem targetEqCexp (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (logNumberField_3 : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, logNumberField_3⟩]

theorem measurableTarget (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem targetNonneg {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have hreImpl : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (hreImpl u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem intervalIntegrableTarget {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (measurableTarget γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := targetNonneg hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem targetCexp {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (logNumberField_3 : u ≤ T) (hav : a ≤ v) (hvT : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have hreImpl : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have hValueEqZero_27 : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have hvImpl : 0 ≤ v := ha.trans hav
  rw [targetEqCexp γ ψ u0 T τ hu logNumberField_3, targetEqCexp γ ψ u0 T τ hvImpl hvT]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set boundedDegreePolynomial := u0 / (u0 + a) with hba
  set isUnitDet_2 := (ψ τ * cexp (γ * u * I)).re with hgu
  set inrLeValuation := (ψ τ * cexp (γ * v * I)).re with hgvImpl
  have hAbsLeIdentity_17 := abs_le.mp (hreImpl u)
  have hSubNeMapZero : 0 ≤ boundedDegreePolynomial := div_nonneg hValueEqZero_27.le (by linarith)
  have hDivNonnegIdentity_7 : 0 ≤ bv := div_nonneg hValueEqZero_27.le (by linarith)
  have hMulEqBy_237 : |bu - bv| ≤ boundedDegreePolynomial * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos hValueEqZero_27, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ boundedDegreePolynomial * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |isUnitDet_2 - inrLeValuation| ≤ |γ| * |u - v| := by
    have e : isUnitDet_2 - inrLeValuation = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, hgvImpl, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have hexpImpl : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
      have e2 : cexp (γ * u * I) - cexp (γ * v * I) =
          cexp (γ * v * I) * (cexp (I * ((γ * (u - v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e2, norm_mul, show (γ : ℂ) * v * I = ((γ * v : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
    calc ‖ψ τ‖ * ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ 1 * (|γ| * |u - v|) :=
          mul_le_mul (hψ τ) hexpImpl (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have hDivLeDivOfNonnegLeftIdentity_3 : bv ≤ boundedDegreePolynomial := div_le_div_of_nonneg_left hValueEqZero_27.le (by linarith) (by linarith)
  have h1 : |1 + isUnitDet_2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + isUnitDet_2) - bv * (1 + inrLeValuation) = (bu - bv) * (1 + isUnitDet_2) + bv * (isUnitDet_2 - inrLeValuation) := by ring
  rw [e]
  calc |(bu - bv) * (1 + isUnitDet_2) + bv * (isUnitDet_2 - inrLeValuation)| ≤ |bu - bv| * |1 + isUnitDet_2| + bv * |isUnitDet_2 - inrLeValuation| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hDivNonnegIdentity_7]
    _ ≤ (boundedDegreePolynomial * |u - v|) * 2 + boundedDegreePolynomial * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul hMulEqBy_237 h1 (abs_nonneg _) (by positivity))
          (mul_le_mul hDivLeDivOfNonnegLeftIdentity_3 hguv (abs_nonneg _) hSubNeMapZero)
    _ = (2 + |γ|) * boundedDegreePolynomial * |u - v| := by ring

theorem measurableInProof_15 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (rangeTarget γ ψ u0 T Δ R τ) := by
  unfold rangeTarget
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem targetIdentity_2 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (hValueNonneg_26 : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    rangeTarget γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold rangeTarget
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ hNeInProof
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hNeInProof
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hValueNonneg_26.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hValueNonneg_26.le
      linarith
    have b1Impl : r' < r + 1 := by exact_mod_cast a1
    have b2Impl : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem valueEqZero_334 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    rangeTarget γ ψ u0 T Δ R τ u = 0 := by
  unfold rangeTarget
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem targetNonneg_2 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (hValueNonneg_26 : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := intervalIntegrableTarget (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (targetNonneg hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (targetNonneg hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 hValueNonneg_26.le, (div_le_iff₀ hValueNonneg_26).mpr ?_⟩
  nlinarith

theorem valueNonneg_146 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (hValueNonneg_26 : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ rangeTarget γ ψ u0 T Δ R τ u ∧ rangeTarget γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [targetIdentity_2 γ ψ u0 T hValueNonneg_26 hr τ h1 h2]
    exact targetNonneg_2 hψ hu0 T hValueNonneg_26 r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [valueEqZero_334 γ ψ u0 T Δ R τ h']
    norm_num

theorem targetDiv {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (hValueNonneg_26 : 0 < Δ) {r : ℕ} (realInProof_70 : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have hValueEqZero_27 : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hb0Impl : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg hValueEqZero_27.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set submonoidInProof_6 := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with polynomialInProof_118
  have hI := intervalIntegrableTarget (γ := γ) hψ hValueEqZero_27 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v hvImpl
    rw [Set.uIoc_of_le hle] at hvImpl
    rw [Real.norm_eq_abs]
    refine (targetCexp hψ hu0 hr0 hvImpl.1.le (hvImpl.2.trans realInProof_70) hu1 (hu2.trans realInProof_70) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hb0Impl)
    rw [abs_le]
    constructor <;> nlinarith [hvImpl.1, hvImpl.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have hNatAbsIdentity : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [hNatAbsIdentity, Real.norm_eq_abs, abs_of_pos hValueNonneg_26] at hn
  have e : submonoidInProof_6 / Δ - target γ ψ u0 T τ u = (submonoidInProof_6 - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos hValueNonneg_26, div_le_iff₀ hValueNonneg_26]
  calc |submonoidInProof_6 - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end ArtinLSeries.IntervalIntegralEVariationOnTheory.NormExpIMulOfRealSubOneLeMonoFunTheory
