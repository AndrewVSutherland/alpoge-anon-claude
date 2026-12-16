module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiLeLog2
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiIdentity4

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem maxRexpEqRexp_2 {u : ℝ} (hu : 0 ≤ u) :
    maxRexp_2 0 u = 12 * rexp (-(1 * u)) - 24 * rexp (-(2 * u)) + 12 * rexp (-(3 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast rexpIdentity 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast rexpIdentity 2 u
  have e3Impl : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast rexpIdentity 3 u
  simp only [maxRexp_2, zero_sub, max_eq_left h1, e1, e2, e3Impl]
  ring

theorem mulEqMaxRexp {u : ℝ} (hu : 0 ≤ u) :
    (∑ k : Fin 3, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u)) =
      maxRexp_2 0 u := by
  rw [maxRexpEqRexp_2 hu, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul]
  ring

theorem ioiIdentity_15 : ∫ u in Ioi (0 : ℝ), maxRexp_2 0 u = 4 := by
  have hE : ∀ σ : ℝ, 0 < σ →
      Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrableOnGtRexp_4 hσ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => maxRexpEqRexp_2 (le_of_lt hu),
    integral_add, integral_sub]
  · simp only [integral_const_mul, ioiIdentity_7 (by norm_num : (0 : ℝ) < 1),
      ioiIdentity_7 (by norm_num : (0 : ℝ) < 2),
      ioiIdentity_7 (by norm_num : (0 : ℝ) < 3)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)

theorem integrableOnGtMaxRexp_2 (T : ℝ) {t A B : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ A + B * v) :
    IntegrableOn (fun v => maxRexp_2 T v * f v) (Ioi t) := by
  have hc := continuousMaxRexp_2 T
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi ht)
  refine (((integrableOnGtRexp_4 one_pos).const_mul (12 * rexp T * A)).add
    ((integrableOnGtExp one_pos).const_mul (12 * rexp T * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hvImpl
  have hv' : (0 : ℝ) < v := hvImpl
  obtain ⟨d0, d1⟩ := maxRexpNonneg_2 T v
  have hfv := hfb v hv'.le
  have hAB : 0 ≤ A + B * v := (abs_nonneg _).trans hfv
  have hex : rexp (T - v) = rexp T * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
  simp only [Pi.add_apply, one_mul]
  calc maxRexp_2 T v * |f v| ≤ (12 * rexp (T - v)) * (A + B * v) :=
        mul_le_mul d1 hfv (abs_nonneg _) (by positivity)
    _ = 12 * rexp T * A * rexp (-v) + 12 * rexp T * B * (v * rexp (-v)) := by rw [hex]; ring

theorem absOfNonnegAbsAddLe {v : ℝ} (hvImpl : 0 ≤ v) :
    |v + iocPrimeExp v| ≤ 0 + 2 * v := by
  have h := intervalIntegralNormIntegralLeOfLe v
  rw [abs_of_nonneg hvImpl] at h
  calc |v + iocPrimeExp v| ≤ |v| + |iocPrimeExp v| := abs_add_le _ _
    _ ≤ 0 + 2 * v := by rw [abs_of_nonneg hvImpl]; linarith

end ZeroFreeHalfPlane
