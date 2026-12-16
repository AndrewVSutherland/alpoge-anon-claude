module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiLeLog2

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem maxRexpLeRexp_2 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    maxRexp t v - maxRexp t' v ≤ 12 * (rexp (t' - v) - rexp (t - v)) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0Impl : 0 ≤ b := le_max_right _ _
  have ha1Impl : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have toIntegerInProof : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  simp only [maxRexp]
  nlinarith

theorem ioiLeLog_2 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v ≤
      12 * Real.log 4 * (x' - x) / x := by
  have hx0 : 0 < x := by linarith
  have hMulNeZeroDistinct : 0 < x' := by linarith
  have hlength : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hltInProof : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hptImpl : ∀ v, (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v ≤
      12 * Real.log 4 * (x' - x) * rexp (-v) := by
    intro v
    have hc := maxRexpLeRexp_2 hlength v
    have hd : maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v =
        (maxRexp (Real.log x) v - maxRexp (Real.log x') v) * rexp (-v) := by
      simp only [maxRexpRexp]
      ring
    have he1 : rexp (Real.log x' - v) = x' * rexp (-v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hMulNeZeroDistinct]
    have he2Impl : rexp (Real.log x - v) = x * rexp (-v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx0]
    rw [he1, he2Impl] at hc
    have logHeightLeFinrank : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (-v)
    have h0 := (rexpNonneg hlength v).1
    rw [hd] at h0 ⊢
    have hAlgebraMapEqValuation : 0 ≤ maxRexp (Real.log x) v - maxRexp (Real.log x') v :=
      (maxRexpNonneg hlength v).1
    calc (maxRexp (Real.log x) v - maxRexp (Real.log x') v) * rexp (-v) * g v
        ≤ (12 * (x' * rexp (-v) - x * rexp (-v)) * rexp (-v)) * (Real.log 4 * rexp v) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc hE.le) (hg v) (hg0 v) (by
            have : 0 ≤ x' * rexp (-v) - x * rexp (-v) := by nlinarith
            positivity)
      _ = 12 * Real.log 4 * (x' - x) * rexp (-v) := by
          linear_combination (12 * Real.log 4 * (x' - x) * rexp (-v)) * logHeightLeFinrank
  have hEi : IntegrableOn (fun v => 12 * Real.log 4 * (x' - x) * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * (x' - x))
    simp only [neg_mul, one_mul] at h
    exact h
  calc ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), 12 * Real.log 4 * (x' - x) * rexp (-v) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (rexpNonneg hlength v).1 (hg0 v))
          hEi (Eventually.of_forall hptImpl)
    _ = 12 * Real.log 4 * (x' - x) / x := by
        rw [integral_const_mul, integral_exp_neg_Ioi, Real.exp_neg, Real.exp_log hx0,
          div_eq_mul_inv]

end ZeroFreeHalfPlane
