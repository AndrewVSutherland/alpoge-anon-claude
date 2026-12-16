module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.AbsOfNonnegAbsAddLe

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem ioiEqIoiRexp {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, maxRexp_2 T v * (v + iocPrimeExp v) =
      ioiRexp T + 4 * T + ∫ u in Ioi (0 : ℝ), maxRexp_2 0 u * u := by
  have hT0Impl : 0 ≤ T := ht.trans hT
  have hD := continuousInProof_41
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v hvImpl => by simp [maxRexpEqZero_2 (not_lt.1 hvImpl.2)])]
  have hs := ioiIdentity_5
    (fun u => maxRexp_2 T (u + T) * ((u + T) + iocPrimeExp (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have hptImpl : ∀ u ∈ Ioi (0 : ℝ), maxRexp_2 T (u + T) * ((u + T) + iocPrimeExp (u + T)) =
      maxRexp_2 0 u * iocPrimeExp (T + u) + T * maxRexp_2 0 u +
        maxRexp_2 0 u * u := by
    intro u _
    rw [maxRexpIdentity_2, add_comm u T]
    ring
  have hDb : ∀ u, 0 ≤ u → |iocPrimeExp (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := intervalIntegralNormIntegralLeOfLe (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have i1Impl : IntegrableOn (fun u => maxRexp_2 0 u * iocPrimeExp (T + u)) (Ioi 0) :=
    integrableOnGtMaxRexp_2 0 le_rfl (by fun_prop) hDb
  have i2Impl : IntegrableOn (fun u => maxRexp_2 0 u * 1) (Ioi 0) :=
    integrableOnGtMaxRexp_2 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have i3Impl : IntegrableOn (fun u => maxRexp_2 0 u * u) (Ioi 0) :=
    integrableOnGtMaxRexp_2 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have hIntegrableOnEqBy_4 : IntegrableOn (fun u => T * maxRexp_2 0 u) (Ioi 0) := by
    have h := i2Impl.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi hptImpl, integral_add
    (f := fun u => maxRexp_2 0 u * iocPrimeExp (T + u) + T * maxRexp_2 0 u)
    (i1Impl.add hIntegrableOnEqBy_4) i3Impl,
    integral_add i1Impl hIntegrableOnEqBy_4, integral_const_mul, ioiIdentity_15]
  have hS : ∫ u in Ioi (0 : ℝ), maxRexp_2 0 u * iocPrimeExp (T + u) =
      ioiRexp T := by
    unfold ioiRexp ioiRexp_2
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [mulEqMaxRexp (le_of_lt hu)]
  rw [hS]
  ring

theorem ioiEqLog_2 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) * iocPrime (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (ioiRexp (Real.log x') - ioiRexp (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have ht0Impl : 0 ≤ Real.log x := Real.log_nonneg hx
  have httImpl : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := continuousInProof_41
  have hP := continuousGtIocPrime
  have c1 := continuousMaxRexp (Real.log x)
  have c2 := continuousMaxRexp (Real.log x')
  have hwt := integrableOnGtLog hx hxx hP iocPrimeNonneg_2
    iocPrimeLeLog
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (maxRexp t v - maxRexp t' v) *
      (1 + (iocPrime (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [maxRexpRexp]
    ring
  have hb : ∀ v, 0 ≤ v → |v + iocPrimeExp v| ≤ 0 + 2 * v :=
    fun v hvImpl => absOfNonnegAbsAddLe hvImpl
  have h1 := integrableOnGtMaxRexp_2 t ht0Impl (f := fun v => v + iocPrimeExp v)
    (by fun_prop) hb
  have h2 := integrableOnGtMaxRexp_2 t' ht0Impl (f := fun v => v + iocPrimeExp v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (maxRexp_2 t v - maxRexp_2 t' v) *
      (v + iocPrimeExp v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (maxRexp t v - maxRexp t' v) * (v + iocPrimeExp v) := by
    fun_prop
  have hzeroImpl : Tendsto (fun v => (maxRexp t v - maxRexp t' v) * (v + iocPrimeExp v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [maxRexpEqZero le_rfl, maxRexpEqZero httImpl] using h
  have hinf : Tendsto (fun v => (maxRexp t v - maxRexp t' v) * (v + iocPrimeExp v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v hvImpl
    obtain ⟨n0, n1⟩ := maxRexpNonneg httImpl v
    have hbv := absOfNonnegAbsAddLe hvImpl
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (maxRexp t v - maxRexp t' v) * |v + iocPrimeExp v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have hSecondIdentity := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => maxRexp t v - maxRexp t' v)
    (u' := fun v => maxRexp_2 t v - maxRexp_2 t' v)
    (v := fun v => v + iocPrimeExp v)
    (v' := fun v => 1 + (iocPrime (rexp v) * rexp (-v) - 1))
    (fun v _ => (hasDerivAtMaxRexp t v).sub (hasDerivAtMaxRexp t' v))
    (fun v _ => (hasDerivAt_id' v).add (hasDerivAtIocPrime_2 v))
    huv hu'v hzeroImpl hinf
  beta_reduce at hSecondIdentity
  have hlhs : ∫ v in Ioi t, (maxRexpRexp t v - maxRexpRexp t' v) * iocPrime (rexp v) =
      ∫ v in Ioi t, (maxRexp t v - maxRexp t' v) *
        (1 + (iocPrime (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [maxRexpRexp]
    ring
  have hsplit : ∫ v in Ioi t, (maxRexp_2 t v - maxRexp_2 t' v) *
      (v + iocPrimeExp v) =
      (∫ v in Ioi t, maxRexp_2 t v * (v + iocPrimeExp v)) -
        ∫ v in Ioi t, maxRexp_2 t' v * (v + iocPrimeExp v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, hSecondIdentity, hsplit, ioiEqIoiRexp ht0Impl le_rfl,
    ioiEqIoiRexp ht0Impl httImpl]
  ring

end ZeroFreeHalfPlane
