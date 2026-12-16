module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiIdentity

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology SpaceIsOpenCondition_3

noncomputable def ioiRexp_2 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem ioiRexpIdentity_2 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ioiRexp_2 a r D t = ioiRexp_2 a r (fun v => D (max v 0)) t := by
  unfold ioiRexp_2
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem ioiRexpEqSum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    ioiRexp_2 a r D t = ∑ k, a k * ioiRexp_4 (r k) D t := by
  unfold ioiRexp_2 ioiRexp_4
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrableOnGtRexp hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem existsNNRealLipschitzOnWith_2 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (ioiRexp_2 a r D) (Set.Ici 0) := by
  have hL := lipschitzWithGtMax hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, ioiRexpIdentity_2 a r D ht, ioiRexpIdentity_2 a r D ht',
    ioiRexpEqSum hr hL ht, ioiRexpEqSum hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact distBound_183 hL (hr k) ht ht'

theorem tendstoIoiRexp {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (ioiRexp_2 a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitzWithGtMax hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v hvImpl => by simp only [max_eq_left hvImpl])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (tendstoIoiRexp_2 hL (hr k) hc').const_mul (a k)
  have hvalImpl : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hvalImpl]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [ioiRexpIdentity_2 a r D ht, ioiRexpEqSum hr hL ht]

theorem ioiIdentity_4 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (ioiRexp_2 a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitzWithGtMax hD
  have hDe : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have hptImpl : ∀ t ∈ Set.Ioi (0 : ℝ), (ioiRexp_2 a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((ioiRexp_4 (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [ioiRexpIdentity_2 a r D ht'.le, ioiRexpEqSum hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hptImpl, integral_finsetSum _ fun k _ =>
    (integrableOnGtExp_3 hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ioiIdentity_8 hL (hr k) hs (hsr k), hDe s, hDe (r k)]
  ring

end ZeroFreeHalfPlane
