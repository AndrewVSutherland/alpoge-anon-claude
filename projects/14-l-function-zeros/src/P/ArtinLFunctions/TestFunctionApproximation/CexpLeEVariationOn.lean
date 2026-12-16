module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

theorem intervalIntegrableVolume_2 {g : ℝ → ℝ} {K : ℝ} (hg : Measurable g)
    (hK : ∀ u, |g u| ≤ K) (c d : ℝ) : IntervalIntegrable g volume c d :=
  (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume c d).mono_fun
    hg.aestronglyMeasurable (ae_of_all _ fun u => by
      simp only [Real.norm_eq_abs]
      exact (hK u).trans (le_abs_self K))

theorem integrableOnIcc {g : ℝ → ℝ} {K : ℝ} (hg : Measurable g)
    (hK : ∀ u, |g u| ≤ K) (c d : ℝ) : IntegrableOn g (Set.Icc c d) := by
  have hc : IntegrableOn (fun _ : ℝ => K) (Set.Icc c d) volume := continuous_const.integrableOn_Icc
  exact hc.mono' hg.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hK u)

theorem integralLeEVariationOn {P : ℝ → ℝ} (hSubringGtMvPolynomial : Measurable P) {C : ℝ}
    (hPb : ∀ u, |P u| ≤ C) {W : ℝ}
    (hW : ∀ (n : ℕ) (x : ℕ → ℝ), Monotone x →
      ∑ i ∈ Finset.range n, |P (x (i + 1)) - P (x i)| ≤ W)
    {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, |P (u + h) - P u| ≤ h * W := by
  have hbdImpl : ∀ u, |P (u + h) - P u| ≤ 2 * C := fun u => by
    have h1 := abs_le.mp (hPb (u + h))
    have h2 := abs_le.mp (hPb u)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hbd' : ∀ u, |(|P (u + h) - P u|)| ≤ 2 * C := fun u => (abs_abs _).trans_le (hbdImpl u)
  have hfm : Measurable fun u => |P (u + h) - P u| :=
    continuous_abs.measurable.comp ((hSubringGtMvPolynomial.comp (measurable_add_const h)).sub hSubringGtMvPolynomial)
  set x : ℕ → ℝ := fun k => a + k * h with hx
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b ≤ x N := by
    refine ⟨⌈(b - a) / h⌉₊, ?_⟩
    have h3 := Nat.le_ceil ((b - a) / h)
    rw [div_le_iff₀ hh] at h3
    simp only [hx]; linarith
  have hxs : ∀ k : ℕ, x (k + 1) = h + x k := fun k => by simp only [hx]; push_cast; ring
  have hshift : ∀ c : ℝ, Measurable fun s => |P (s + c + h) - P (s + c)| := fun c =>
    hfm.comp (measurable_add_const c)
  have hx0 : x 0 = a := by simp [hx]
  calc ∫ u in a..b, |P (u + h) - P u|
      ≤ ∫ u in x 0..x N, |P (u + h) - P u| := by
        rw [hx0]
        exact intervalIntegral.integral_mono_interval le_rfl hab hN
          (ae_of_all _ fun u => abs_nonneg _) (intervalIntegrableVolume_2 hfm hbd' _ _)
    _ = ∑ k ∈ Finset.range N, ∫ u in x k..x (k + 1), |P (u + h) - P u| :=
        (intervalIntegral.sum_integral_adjacent_intervals
          fun k _ => intervalIntegrableVolume_2 hfm hbd' _ _).symm
    _ = ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..h, |P (s + x k + h) - P (s + x k)| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_comp_add_right (fun u => |P (u + h) - P u|), zero_add, hxs]
    _ = ∫ s in (0 : ℝ)..h, ∑ k ∈ Finset.range N, |P (s + x k + h) - P (s + x k)| :=
        (intervalIntegral.integral_finset_sum fun k _ =>
          intervalIntegrableVolume_2 (hshift (x k)) (fun u => hbd' _) _ _).symm
    _ ≤ ∫ _ in (0 : ℝ)..h, W := by
        refine intervalIntegral.integral_mono_on hh.le ?_ intervalIntegrable_const fun s _ => ?_
        · refine intervalIntegrableVolume_2 (K := (N : ℝ) * (2 * C))
            (Finset.measurable_sum _ fun k _ => hshift (x k)) (fun u => ?_) _ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun k _ => (abs_abs _).le.trans (hbdImpl _)).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        · have hy : Monotone fun k : ℕ => s + x k := fun i j hij => by
            have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i : ℝ) ≤ j) hh.le
            show s + x i ≤ s + x j
            simp only [hx]
            linarith
          refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) (hW N _ hy)
          rw [hxs, show s + (h + x k) = s + x k + h by ring]
    _ = h * W := by simp

theorem cexpLeIntegral {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    ‖cexpInProof_4 T F t‖ ≤ ∫ u in (0 : ℝ)..T, |F u| := by
  have hn : ∀ u : ℝ, ‖(F u : ℂ) * Complex.exp (t * u * Complex.I)‖ = |F u| := fun u => by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  unfold cexpInProof_4
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans (le_of_eq ?_)
  congr 1
  ext u
  exact hn u

theorem cexpLeEVariationOn {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} {M : ℝ}
    (monicInProof_34 : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T))
    (hM : ∀ u ∈ Set.Icc 0 T, |F u| ≤ M) {t : ℝ} (ht : t ≠ 0) :
    ‖cexpInProof_4 T F t‖ ≤ 2 * (2 * M + (eVariationOn F (Set.Icc 0 T)).toReal) / |t| := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hM0Impl : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have htposImpl : 0 < |t| := abs_pos.mpr ht
  set h := Real.pi / |t| with isLocalInProof
  have hpos : 0 < h := div_pos Real.pi_pos htposImpl
  set G : ℝ → ℝ := Set.indicator (Set.Icc 0 T) F with hG
  set P : ℝ → ℝ := fun u => F (max 0 (min u T)) with hP
  have monicInProof_33 : Measurable G := monicInProof_34.indicator measurableSet_Icc
  have hclImpl : ∀ u, max 0 (min u T) ∈ Set.Icc 0 T := fun u =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hSubringGtMvPolynomial : Measurable P :=
    monicInProof_34.comp (continuous_const.max (continuous_id.min continuous_const)).measurable
  have hPb : ∀ u, |P u| ≤ M := fun u => hM _ (hclImpl u)
  have hMonotone : ∀ (n : ℕ) (x : ℕ → ℝ), Monotone x →
      ∑ i ∈ Finset.range n, |P (x (i + 1)) - P (x i)| ≤ V := by
    intro n x hx
    have hmono : Monotone fun u : ℝ => max 0 (min u T) := fun u v huv =>
      max_le_max le_rfl (min_le_min huv le_rfl)
    have h1 : eVariationOn P Set.univ ≤ eVariationOn F (Set.Icc 0 T) :=
      eVariationOn.comp_le_of_monotoneOn F (fun u => max 0 (min u T)) (hmono.monotoneOn _)
        (fun u _ => hclImpl u)
    have h2 := eVariationOn.sum_le (f := P) (n := n) hx (fun i => Set.mem_univ (x i))
    have h3 : ∑ i ∈ Finset.range n, edist (P (x (i + 1))) (P (x i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, |P (x (i + 1)) - P (x i)|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [edist_dist, Real.dist_eq]
    rw [h3] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal hbv).mp (h2.trans h1)
  have intermediateFieldAdjoin_53 : Complex.exp (↑t * ↑h * Complex.I) = -1 := by
    rcases ht.lt_or_gt with subIff_4 | htp
    · have e : t * h = -Real.pi := by
        rw [isLocalInProof, abs_of_neg subIff_4]; field_simp
      rw [← Complex.ofReal_mul, e, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
    · have e : t * h = Real.pi := by
        rw [isLocalInProof, abs_of_pos htp]; field_simp
      rw [← Complex.ofReal_mul, e, Complex.exp_pi_mul_I]
  have hmul : ∀ g : ℝ → ℝ, Integrable g → Measurable g →
      Integrable (fun u : ℝ => (g u : ℂ) * Complex.exp (t * u * Complex.I)) := by
    intro g hg hgm
    refine (hg.ofReal (𝕜 := ℂ)).mono (by fun_prop : Measurable fun u : ℝ =>
      (g u : ℂ) * Complex.exp (t * u * Complex.I)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_rfl
  have hSubringIdentity_3 : Integrable G := by
    have hc : IntegrableOn (fun _ : ℝ => M) (Set.Icc 0 T) := continuous_const.integrableOn_Icc
    refine (hc.integrable_indicator measurableSet_Icc).mono' monicInProof_33.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Set.Icc 0 T
    · simp only [hG, Set.indicator_of_mem hu, Real.norm_eq_abs]; exact hM u hu
    · simp [hG, Set.indicator_of_notMem hu]
  have hA : cexpInProof_4 T F t = ∫ u, (G u : ℂ) * Complex.exp (t * u * Complex.I) := by
    unfold cexpInProof_4
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Icc 0 T
    · simp [hG, Set.indicator_of_mem hu]
    · simp [hG, Set.indicator_of_notMem hu]
  have hB : ∫ u, (G (u + h) : ℂ) * Complex.exp (t * u * Complex.I) =
      -∫ u, (G u : ℂ) * Complex.exp (t * u * Complex.I) := by
    have e1 := integral_add_right_eq_self (μ := volume)
      (fun v : ℝ => (G v : ℂ) * Complex.exp (t * (v - h) * Complex.I)) h
    simp only [Complex.ofReal_add, add_sub_cancel_right] at e1
    rw [e1, ← integral_neg]
    congr 1
    ext v
    rw [show (t : ℂ) * (v - h) * Complex.I = t * v * Complex.I - t * h * Complex.I by ring,
      Complex.exp_sub, intermediateFieldAdjoin_53]
    ring
  have hI1 := hmul G hSubringIdentity_3 monicInProof_33
  have hI2 : Integrable fun u : ℝ => (G (u + h) : ℂ) * Complex.exp (t * u * Complex.I) :=
    hmul _ (hSubringIdentity_3.comp_add_right h) (monicInProof_33.comp (measurable_add_const h))
  have h2 : 2 * cexpInProof_4 T F t =
      ∫ u, ((G u - G (u + h) : ℝ) : ℂ) * Complex.exp (t * u * Complex.I) := by
    have e : ∀ u : ℝ, ((G u - G (u + h) : ℝ) : ℂ) * Complex.exp (t * u * Complex.I) =
        (G u : ℂ) * Complex.exp (t * u * Complex.I) -
          (G (u + h) : ℂ) * Complex.exp (t * u * Complex.I) := fun u => by push_cast; ring
    simp_rw [e]
    rw [integral_sub hI1 hI2, hB, hA]
    ring
  have hnorm : ∀ u : ℝ, ‖((G u - G (u + h) : ℝ) : ℂ) * Complex.exp (t * u * Complex.I)‖ =
      |G u - G (u + h)| := fun u => by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hptImpl : ∀ u, |G u - G (u + h)| ≤
      Set.indicator (Set.Icc (-h) T) (fun u => |P (u + h) - P u|) u +
        (Set.indicator (Set.Ico (-h) 0) (fun _ => M) u +
          Set.indicator (Set.Ioc (T - h) T) (fun _ => M) u) := by
    intro u
    have n1 : 0 ≤ Set.indicator (Set.Icc (-h) T) (fun u => |P (u + h) - P u|) u :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have n2Impl : 0 ≤ Set.indicator (Set.Ico (-h) 0) (fun _ => M) u :=
      Set.indicator_nonneg (fun _ _ => hM0Impl) _
    have toNNRealSubmodule : 0 ≤ Set.indicator (Set.Ioc (T - h) T) (fun _ => M) u :=
      Set.indicator_nonneg (fun _ _ => hM0Impl) _
    by_cases hu : u ∈ Set.Icc 0 T <;> by_cases hvImpl : u + h ∈ Set.Icc 0 T
    · have hAsIdealIff : P u = F u := by simp only [hP]; rw [min_eq_left hu.2, max_eq_right hu.1]
      have hPv : P (u + h) = F (u + h) := by
        simp only [hP]; rw [min_eq_left hvImpl.2, max_eq_right hvImpl.1]
      have hmem : u ∈ Set.Icc (-h)    T := ⟨by linarith [hu.1], hu.2⟩
      simp only [Set.indicator_of_mem hmem]
      simp only [hG, Set.indicator_of_mem hu, Set.indicator_of_mem hvImpl, ← hAsIdealIff, ← hPv]
      rw [abs_sub_comm]
      linarith
    · have hv' : T < u + h := by
        by_contra hc
        push_neg at hc
        exact hvImpl ⟨by linarith [hu.1], hc⟩
      have hmem : u ∈ Set.Ioc (T - h) T := ⟨by linarith, hu.2⟩
      simp only [Set.indicator_of_mem hmem]
      simp only [hG, Set.indicator_of_mem hu, Set.indicator_of_notMem hvImpl, sub_zero]
      linarith [hM u hu]
    · have hu' : u < 0 := by
        by_contra hc
        push_neg at hc
        exact hu ⟨hc, by linarith [hvImpl.2]⟩
      have hmem : u ∈ Set.Ico (-h) 0 := ⟨by linarith [hvImpl.1], hu'⟩
      simp only [Set.indicator_of_mem hmem]
      simp only [hG, Set.indicator_of_notMem hu, Set.indicator_of_mem hvImpl, zero_sub, abs_neg]
      linarith [hM (u + h) hvImpl]
    · simp only [hG, Set.indicator_of_notMem hu, Set.indicator_of_notMem hvImpl, sub_zero, abs_zero]
      linarith
  have hL : Integrable fun u => |G u - G (u + h)| :=
    (hSubringIdentity_3.sub (hSubringIdentity_3.comp_add_right h)).abs
  have hR1 : Integrable (Set.indicator (Set.Icc (-h) T) fun u => |P (u + h) - P u|) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    refine integrableOnIcc (g := fun u => |P (u + h) - P u|) (K := 2 * M)
      (continuous_abs.measurable.comp ((hSubringGtMvPolynomial.comp (measurable_add_const h)).sub hSubringGtMvPolynomial))
      (fun u => ?_) _ _
    have h1 := abs_le.mp (hPb (u + h))
    have h2 := abs_le.mp (hPb u)
    rw [abs_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hR2Impl : Integrable (Set.indicator (Set.Ico (-h) 0) fun _ => M) := by
    have hc : IntegrableOn (fun _ : ℝ => M) (Set.Icc (-h) 0) volume :=
      continuous_const.integrableOn_Icc
    exact (hc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hR3 : Integrable (Set.indicator (Set.Ioc (T - h) T) fun _ => M) := by
    have hc : IntegrableOn (fun _ : ℝ => M) (Set.Icc (T - h) T) volume :=
      continuous_const.integrableOn_Icc
    exact (hc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hIntegrableGtIndicator : Integrable fun u => Set.indicator (Set.Ico (-h) 0) (fun _ => M) u +
      Set.indicator (Set.Ioc (T - h) T) (fun _ => M) u := hR2Impl.add hR3
  have hD : ∫ u, |G u - G (u + h)| ≤ h * V + (h * M + h * M) := by
    calc ∫ u, |G u - G (u + h)|
        ≤ ∫ u, (Set.indicator (Set.Icc (-h) T) (fun u => |P (u + h) - P u|) u +
            (Set.indicator (Set.Ico (-h) 0) (fun _ => M) u +
              Set.indicator (Set.Ioc (T - h) T) (fun _ => M) u)) :=
          integral_mono hL (hR1.add hIntegrableGtIndicator) hptImpl
      _ = (∫ u in Set.Icc (-h) T, |P (u + h) - P u|) + (h * M + h * M) := by
          rw [integral_add hR1 hIntegrableGtIndicator, integral_add hR2Impl hR3, integral_indicator measurableSet_Icc,
            integral_indicator_const _ measurableSet_Ico,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]
          ring
      _ ≤ h * V + (h * M + h * M) := by
          gcongr
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          exact integralLeEVariationOn hSubringGtMvPolynomial hPb hMonotone hpos (by linarith)
  have hmainImpl : ‖(2 : ℂ) * cexpInProof_4 T F t‖ ≤ h * V + (h * M + h * M) := by
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans hD)
    congr 1
    ext u
    exact hnorm u
  have h2n : ‖(2 : ℂ) * cexpInProof_4 T F t‖ = 2 * ‖cexpInProof_4 T F t‖ := by
    rw [norm_mul]; norm_num
  have frInProof_3 : 0 ≤ V + 2 * M := by linarith
  have key : (h * V + (h * M + h * M)) / 2 = Real.pi / 2 * (V + 2 * M) / |t| := by
    rw [isLocalInProof]; ring
  have hfin : ‖cexpInProof_4 T F t‖ ≤ Real.pi / 2 * (V + 2 * M) / |t| := by
    rw [← key]; linarith
  refine hfin.trans ?_
  rw [show 2 * (2 * M + V) = 2 * (V + 2 * M) by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) frInProof_3) htposImpl.le

end ArtinLSeries.IntervalIntegralEVariationOnTheory
