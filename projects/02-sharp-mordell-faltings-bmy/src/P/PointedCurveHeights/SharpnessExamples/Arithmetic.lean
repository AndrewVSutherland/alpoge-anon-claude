import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

def eNNRealOfReal_7 (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem integralLtTop_3 : ∫⁻ u, eNNRealOfReal_7 u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hptImpl : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • eNNRealOfReal_7 (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have h1Impl : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, eNNRealOfReal_7, Complex.norm_polarCoord_symm,
      abs_of_pos h1Impl, smul_eq_mul, ← ENNReal.ofReal_mul h1Impl.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos h1Impl, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • eNNRealOfReal_7 (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT hptImpl
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem normBoundInProof_122 {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem normBoundInProof_109 {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := normBoundInProof_122 hK ha hb hab
  have h2 := normBoundInProof_122 hK ha hc hac
  have h3 := normBoundInProof_122 hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def arithmeticInProof_289 (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem valueNonneg_424 (u : ℂ) : 0 ≤ arithmeticInProof_289 u := by
  unfold arithmeticInProof_289; positivity

theorem prodLeSum_9 {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, arithmeticInProof_289 (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have hfarImpl : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) hfarImpl)
          (by positivity)
    _ = (4 / δ) ^ 3 * arithmeticInProof_289 (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, arithmeticInProof_289]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, arithmeticInProof_289 (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => arithmeticInProof_289 (W - r i))
          (fun i _ => valueNonneg_424 _) (Finset.mem_univ j)

def arithmeticInProof_366 : ℂ := ⟨1 / 2, √2 / 2⟩

def arithmeticInProof_329 : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def arithmeticInProof_357 (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def arithmeticInProof_338 (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def arithmeticInProof_365 (u : ℝ) : ℂ := ⟨2 * u, arithmeticInProof_357 u⟩

def arithmeticInProof_327 (u : ℝ) : ℂ := ⟨2 * u, -arithmeticInProof_357 u⟩

def arithmeticInProof_325 (u : ℝ) : ℝ := -(1 - 2 * u) + arithmeticInProof_338 u

def arithmeticInProof_293 (u : ℝ) : ℝ := -(1 - 2 * u) - arithmeticInProof_338 u

theorem mulEqPow_74 (W : ℂ) : (W - arithmeticInProof_366) * (W - arithmeticInProof_329) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [arithmeticInProof_366, arithmeticInProof_329, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem mulEqPow_51 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - arithmeticInProof_365 u) * (W - arithmeticInProof_327 u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((arithmeticInProof_357 u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, arithmeticInProof_357, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [arithmeticInProof_365, arithmeticInProof_327, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((arithmeticInProof_357 u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem mulEqPow_70 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - arithmeticInProof_325 u) * (W - arithmeticInProof_293 u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((arithmeticInProof_338 u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, arithmeticInProof_338, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [arithmeticInProof_325, arithmeticInProof_293]
  push_cast
  linear_combination -hn

theorem finsuppMembershipEqPow_5 {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (finsuppMembership (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - arithmeticInProof_366) * (W - arithmeticInProof_329)) *
      ((W - arithmeticInProof_365 (1 / ((t : ℝ) + 1))) * (W - arithmeticInProof_327 (1 / ((t : ℝ) + 1)))) *
      ((W - arithmeticInProof_325 (1 / ((t : ℝ) + 1))) * (W - arithmeticInProof_293 (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [mulEqPow_74, mulEqPow_51 hu0 (by linarith), mulEqPow_70 hu0 hu1]
  have hNeInProof : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [finsuppMembership, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def arithmeticInProof_277 (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, arithmeticInProof_289 (W - ![x, arithmeticInProof_366, arithmeticInProof_329, (arithmeticInProof_293 u : ℂ)] j)

theorem normBoundInProof_147 (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, arithmeticInProof_366, arithmeticInProof_329, (d : ℂ)] i -
      ![x, arithmeticInProof_366, arithmeticInProof_329, (d : ℂ)] j‖ := by
  have hreImpl : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have himImpl : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply hreImpl; simp [arithmeticInProof_366, arithmeticInProof_329]; first | (left; linarith) | (right; linarith))
    | (apply himImpl; simp [arithmeticInProof_366, arithmeticInProof_329]; first | (left; linarith) | (right; linarith))

theorem normBoundInProof_210 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖arithmeticInProof_365 u‖ ≤ 2 * ‖arithmeticInProof_365 u - arithmeticInProof_327 u‖ ∧
    ‖arithmeticInProof_365 u‖ ≤ 2 * ‖arithmeticInProof_365 u - (arithmeticInProof_325 u : ℂ)‖ ∧
    ‖arithmeticInProof_327 u‖ ≤ 2 * ‖arithmeticInProof_327 u - (arithmeticInProof_325 u : ℂ)‖ ∧
    -1 / 4 ≤ arithmeticInProof_325 u ∧ arithmeticInProof_325 u ≤ 0 ∧ arithmeticInProof_293 u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have hb0Impl : 0 ≤ arithmeticInProof_357 u := Real.sqrt_nonneg _
  have hb2 : arithmeticInProof_357 u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ arithmeticInProof_357 u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have hn0Impl : 0 ≤ arithmeticInProof_338 u := Real.sqrt_nonneg _
  have hn2 : arithmeticInProof_338 u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : arithmeticInProof_338 u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ arithmeticInProof_338 u := by nlinarith
  have hA : ‖arithmeticInProof_365 u‖ ≤ 2 * arithmeticInProof_357 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [arithmeticInProof_365]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hb0Impl]; linarith
  have hB : ‖arithmeticInProof_327 u‖ ≤ 2 * arithmeticInProof_357 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [arithmeticInProof_327]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hb0Impl]; linarith
  have hAB : 2 * arithmeticInProof_357 u ≤ ‖arithmeticInProof_365 u - arithmeticInProof_327 u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, arithmeticInProof_365, arithmeticInProof_327]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : arithmeticInProof_357 u ≤ ‖arithmeticInProof_365 u - (arithmeticInProof_325 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, arithmeticInProof_365, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : arithmeticInProof_357 u ≤ ‖arithmeticInProof_327 u - (arithmeticInProof_325 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, arithmeticInProof_327, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [arithmeticInProof_325]; linarith
  · simp only [arithmeticInProof_325]; linarith
  · simp only [arithmeticInProof_293]; linarith

theorem valueNonneg_453 (u : ℝ) (x W : ℂ) : 0 ≤ arithmeticInProof_277 u x W :=
  Finset.sum_nonneg fun _ _ => valueNonneg_424 _

theorem normLeAdd_17 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ arithmeticInProof_366) (h2 : W ≠ arithmeticInProof_329) (ha : W ≠ arithmeticInProof_365 u)
    (hb : W ≠ arithmeticInProof_327 u) (hc : W ≠ (arithmeticInProof_325 u : ℂ)) (hd : W ≠ (arithmeticInProof_293 u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - arithmeticInProof_366‖ * ‖W - arithmeticInProof_329‖) *
      (‖W - arithmeticInProof_365 u‖ * ‖W - arithmeticInProof_327 u‖) *
      (‖W - (arithmeticInProof_325 u : ℂ)‖ * ‖W - (arithmeticInProof_293 u : ℂ)‖))) ≤
    18432 * (arithmeticInProof_277 u (arithmeticInProof_365 u) W + arithmeticInProof_277 u (arithmeticInProof_327 u) W +
      arithmeticInProof_277 u (arithmeticInProof_325 u) W) := by
  obtain ⟨hab, hac, hbc, hc1, hc2Impl, hd1Impl, hr1, hr2Impl⟩ := normBoundInProof_210 hu0 hu1
  have subgroupInProof_7 := normBoundInProof_109 (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, arithmeticInProof_366, arithmeticInProof_329, (arithmeticInProof_293 u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * arithmeticInProof_277 u x W := by
    intro x hx1 hx2 hx
    refine prodLeSum_9 _ (by norm_num) (by norm_num)
      (normBoundInProof_147 x _ hx1 hx2 hd1Impl) ?_
    intro i; fin_cases i <;> simpa
  have AddSubgroupDiffDifferentiableData := four (arithmeticInProof_365 u) (by simp [arithmeticInProof_365]; linarith)
    (by simp [arithmeticInProof_365]; linarith) ha
  have repEqZero := four (arithmeticInProof_327 u) (by simp [arithmeticInProof_327]; linarith)
    (by simp [arithmeticInProof_327]; linarith) hb
  have subalgebraValuationSubring := four (arithmeticInProof_325 u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at AddSubgroupDiffDifferentiableData repEqZero subalgebraValuationSubring
  have genSubgroupEquiv : 0 ≤ arithmeticInProof_277 u (arithmeticInProof_365 u) W :=
    Finset.sum_nonneg fun j _ => valueNonneg_424 _
  have CoeffConstantZeroCondition : 0 ≤ arithmeticInProof_277 u (arithmeticInProof_327 u) W :=
    Finset.sum_nonneg fun j _ => valueNonneg_424 _
  have Sc : 0 ≤ arithmeticInProof_277 u (arithmeticInProof_325 u) W :=
    Finset.sum_nonneg fun j _ => valueNonneg_424 _
  have n1 : 0 < ‖W - arithmeticInProof_366‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have n2Impl : 0 < ‖W - arithmeticInProof_329‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have sumLeMul : 0 < ‖W - arithmeticInProof_365 u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - arithmeticInProof_327 u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have notBallCountable : 0 < ‖W - (arithmeticInProof_325 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (arithmeticInProof_293 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - arithmeticInProof_366‖ * ‖W - arithmeticInProof_329‖) *
        (‖W - arithmeticInProof_365 u‖ * ‖W - arithmeticInProof_327 u‖) *
        (‖W - (arithmeticInProof_325 u : ℂ)‖ * ‖W - (arithmeticInProof_293 u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - arithmeticInProof_365 u‖ * ‖W - arithmeticInProof_327 u‖ * ‖W - (arithmeticInProof_325 u : ℂ)‖) *
        (1 / (4 * (‖W - arithmeticInProof_366‖ * ‖W - arithmeticInProof_329‖ * ‖W - (arithmeticInProof_293 u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - arithmeticInProof_365 u‖ + 1 / ‖W - arithmeticInProof_327 u‖ +
          2 / ‖W - (arithmeticInProof_325 u : ℂ)‖)) *
        (1 / (4 * (‖W - arithmeticInProof_366‖ * ‖W - arithmeticInProof_329‖ * ‖W - (arithmeticInProof_293 u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right subgroupInProof_7 (by positivity)
    _ = (9 / 4) * (1 / ‖W - arithmeticInProof_365 u‖ * (1 / ‖W - arithmeticInProof_366‖) *
          (1 / ‖W - arithmeticInProof_329‖) * (1 / ‖W - (arithmeticInProof_293 u : ℂ)‖) +
        1 / ‖W - arithmeticInProof_327 u‖ * (1 / ‖W - arithmeticInProof_366‖) *
          (1 / ‖W - arithmeticInProof_329‖) * (1 / ‖W - (arithmeticInProof_293 u : ℂ)‖) +
        2 * (1 / ‖W - (arithmeticInProof_325 u : ℂ)‖ * (1 / ‖W - arithmeticInProof_366‖) *
          (1 / ‖W - arithmeticInProof_329‖) * (1 / ‖W - (arithmeticInProof_293 u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (arithmeticInProof_277 u (arithmeticInProof_365 u) W + arithmeticInProof_277 u (arithmeticInProof_327 u) W +
        arithmeticInProof_277 u (arithmeticInProof_325 u) W) := by
        norm_num at AddSubgroupDiffDifferentiableData repEqZero subalgebraValuationSubring ⊢
        nlinarith

theorem measurableInProof_38 : Measurable eNNRealOfReal_7 := by
  unfold eNNRealOfReal_7; fun_prop

theorem subEqENNReal_2 (z q : ℂ) :
    eNNRealOfReal_7 (z - (1 - q)) = ENNReal.ofReal (arithmeticInProof_289 ((1 - z) - q)) := by
  unfold eNNRealOfReal_7 arithmeticInProof_289
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem sumEqIntegral (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, eNNRealOfReal_7 (z - (1 - P j)) = 4 * ∫⁻ u, eNNRealOfReal_7 u := by
  rw [lintegral_finsetSum (f := fun j z => eNNRealOfReal_7 (z - (1 - P j))) _
    (fun j _ => measurableInProof_38.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self eNNRealOfReal_7]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sumEqENNReal_3 (u : ℝ) (x z : ℂ) :
    ∑ j, eNNRealOfReal_7 (z - (1 - ![x, arithmeticInProof_366, arithmeticInProof_329, (arithmeticInProof_293 u : ℂ)] j)) =
      ENNReal.ofReal (arithmeticInProof_277 u x (1 - z)) := by
  rw [arithmeticInProof_277, ENNReal.ofReal_sum_of_nonneg (fun j _ => valueNonneg_424 _)]
  simp only [subEqENNReal_2]

theorem eNNRealOfReal_4 : FinsuppMembershipCondition := by
  obtain ⟨κ, hValueNonneg_22, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, eNNRealOfReal_7 u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal integralLtTop_3.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - arithmeticInProof_366, 1 - arithmeticInProof_329, 1 - arithmeticInProof_365 u, 1 - arithmeticInProof_327 u,
      1 - (arithmeticInProof_325 u : ℂ), 1 - (arithmeticInProof_293 u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(finsuppMembership (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, eNNRealOfReal_7 (z - (1 - ![arithmeticInProof_365 u, arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j)) +
         ∑ j, eNNRealOfReal_7 (z - (1 - ![arithmeticInProof_327 u, arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j)) +
         ∑ j, eNNRealOfReal_7 (z - (1 - ![(arithmeticInProof_325 u : ℂ), arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨z1Impl, z2Impl, matrixInProof_62, subringInProof_19, zc, cardIdentityEqZero⟩ := hz
    have w1Impl : 1 - z ≠ arithmeticInProof_366 := fun h => z1Impl (by rw [← h]; ring)
    have w2Impl : 1 - z ≠ arithmeticInProof_329 := fun h => z2Impl (by rw [← h]; ring)
    have expInProof_15 : 1 - z ≠ arithmeticInProof_365 u := fun h => matrixInProof_62 (by rw [← h]; ring)
    have wbImpl : 1 - z ≠ arithmeticInProof_327 u := fun h => subringInProof_19 (by rw [← h]; ring)
    have analyticAtEqDet : 1 - z ≠ (arithmeticInProof_325 u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (arithmeticInProof_293 u : ℂ) := fun h => cardIdentityEqZero (by rw [← h]; ring)
    have R := normLeAdd_17 hu0 hu1 w1Impl w2Impl expInProof_15 wbImpl analyticAtEqDet wd
    have e := finsuppMembershipEqPow_5 ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [sumEqENNReal_3, sumEqENNReal_3, sumEqENNReal_3,
      ← ENNReal.ofReal_add (valueNonneg_453 _ _ _) (valueNonneg_453 _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (valueNonneg_453 _ _ _) (valueNonneg_453 _ _ _))
        (valueNonneg_453 _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - arithmeticInProof_366‖ := norm_pos_iff.2 (sub_ne_zero.2 w1Impl)
    have n2Impl : 0 < ‖1 - z - arithmeticInProof_329‖ := norm_pos_iff.2 (sub_ne_zero.2 w2Impl)
    have sumLeMul : 0 < ‖1 - z - arithmeticInProof_365 u‖ := norm_pos_iff.2 (sub_ne_zero.2 expInProof_15)
    have nb : 0 < ‖1 - z - arithmeticInProof_327 u‖ := norm_pos_iff.2 (sub_ne_zero.2 wbImpl)
    have notBallCountable : 0 < ‖1 - z - (arithmeticInProof_325 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 analyticAtEqDet)
    have nd : 0 < ‖1 - z - (arithmeticInProof_293 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have subIff_4 : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, subIff_4, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 n2Impl))
        (mul_pos sumLeMul nb)) (mul_pos notBallCountable nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, subIff_4, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - arithmeticInProof_366‖ * ‖1 - z - arithmeticInProof_329‖) *
          (‖1 - z - arithmeticInProof_365 u‖ * ‖1 - z - arithmeticInProof_327 u‖) *
          (‖1 - z - (arithmeticInProof_325 u : ℂ)‖ * ‖1 - z - (arithmeticInProof_293 u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - arithmeticInProof_366‖ * ‖1 - z - arithmeticInProof_329‖) *
          (‖1 - z - arithmeticInProof_365 u‖ * ‖1 - z - arithmeticInProof_327 u‖) *
          (‖1 - z - (arithmeticInProof_325 u : ℂ)‖ * ‖1 - z - (arithmeticInProof_293 u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (arithmeticInProof_277 u (arithmeticInProof_365 u) (1 - z) +
            arithmeticInProof_277 u (arithmeticInProof_327 u) (1 - z) +
            arithmeticInProof_277 u (arithmeticInProof_325 u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (arithmeticInProof_277 u (arithmeticInProof_365 u) (1 - z) +
            arithmeticInProof_277 u (arithmeticInProof_327 u) (1 - z) +
            arithmeticInProof_277 u (arithmeticInProof_325 u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, eNNRealOfReal_7 (z - (1 - ![x, arithmeticInProof_366, arithmeticInProof_329, (arithmeticInProof_293 u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => measurableInProof_38.comp (measurable_id.sub_const _)
  unfold eNNRealLeMetric
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(finsuppMembership (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, eNNRealOfReal_7 (z - (1 - ![arithmeticInProof_365 u, arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j)) +
         ∑ j, eNNRealOfReal_7 (z - (1 - ![arithmeticInProof_327 u, arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j)) +
         ∑ j, eNNRealOfReal_7 (z - (1 - ![(arithmeticInProof_325 u : ℂ), arithmeticInProof_366, arithmeticInProof_329,
            (arithmeticInProof_293 u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), sumEqIntegral, sumEqIntegral, sumEqIntegral, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end Arithmetic.MilnorWood.SharpnessExamples
