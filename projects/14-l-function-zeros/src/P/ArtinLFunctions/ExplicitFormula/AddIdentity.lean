module

public import P.ArtinLFunctions.ExplicitFormula.CardCoef
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem normBoundInProof_19 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖artinLSeries_17 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hA : 0 < ξ + h := by linarith
  have e1 : ‖((ξ + h : ℝ) : ℂ) ^ (s + 1)‖ = (ξ + h) ^ (s.re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]
    simp
  have e2 : ‖((ξ : ℝ) : ℂ) ^ (s + 1)‖ = ξ ^ (s.re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ]
    simp
  have e3Impl : ξ ^ (s.re + 1) ≤ (ξ + h) ^ (s.re + 1) :=
    Real.rpow_le_rpow hξ.le (by linarith) (by linarith)
  have e4 : ‖(h : ℂ) * s * (s + 1)‖ = h * ‖s‖ * ‖s + 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hd : 0 < h * ‖s‖ * ‖s + 1‖ :=
    mul_pos (mul_pos hh (norm_pos_iff.mpr hs0)) (norm_pos_iff.mpr hs1)
  unfold artinLSeries_17
  rw [norm_div, e4, div_le_div_iff_of_pos_right hd]
  calc ‖((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)‖
      ≤ ‖((ξ + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖((ξ : ℝ) : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
    _ ≤ 2 * (ξ + h) ^ (s.re + 1) := by
        rw [e1, e2]
        linarith

theorem differentiableAtInProof_4 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (artinLSeries_17 ξ h) s := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hA : ((ξ + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hB : ((ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have ha : DifferentiableAt ℂ (fun w : ℂ => w + 1) s := by fun_prop
  have hn : DifferentiableAt ℂ
      (fun w : ℂ => ((ξ + h : ℝ) : ℂ) ^ (w + 1) - ((ξ : ℝ) : ℂ) ^ (w + 1)) s :=
    (ha.const_cpow (Or.inl hA)).sub (ha.const_cpow (Or.inl hB))
  have hdd : DifferentiableAt ℂ (fun w : ℂ => (h : ℂ) * w * (w + 1)) s := by fun_prop
  exact hn.div hdd (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') hs0) hs1)

theorem addIdentity_539 {ξ h : ℝ} (hh : h ≠ 0) : artinLSeries_17 ξ h 1 = ξ + h / 2 := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  unfold artinLSeries_17
  rw [show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_two, Complex.cpow_two]
  push_cast
  field_simp
  ring

end ArtinLSeries
