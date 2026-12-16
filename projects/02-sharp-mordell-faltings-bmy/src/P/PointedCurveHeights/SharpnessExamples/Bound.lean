import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace SubalgebraIsFractionRingCondition_4

theorem eNNRealLtTop_2 : ∫⁻ x : ℝ, ENNReal.ofReal (1 / (1 + |x|) ^ 3) < ⊤ := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num))
  have := h.lintegral_lt_top
  convert this using 3 with x
  rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, one_div]
  norm_cast

theorem eNNRealLtTop_4 : ∫⁻ z : ℂ, ENNReal.ofReal (1 / (‖z‖ * (1 + ‖z‖) ^ 3)) < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hsetImpl : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ENNReal.ofReal (1 / (‖Complex.polarCoord.symm p‖ * (1 + ‖Complex.polarCoord.symm p‖) ^ 3)) =
      ENNReal.ofReal (1 / (1 + |p.1|) ^ 3) * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos h1, smul_eq_mul, ← ENNReal.ofReal_mul h1.le,
      mul_one]
    congr 1
    field_simp
  rw [setLIntegral_congr_fun (by measurability) hsetImpl]
  calc _ ≤ ∫⁻ p in Set.univ ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal (1 / (1 + |p.1|) ^ 3) * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
        apply lintegral_mono_set
        exact Set.prod_mono (Set.subset_univ _) le_rfl
    _ = (∫⁻ x : ℝ, ENNReal.ofReal (1 / (1 + |x|) ^ 3)) * ∫⁻ _ in Set.Ioo (-π) π, 1 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (1 / (1 + |x|) ^ 3))
          (g := fun _ : ℝ => (1 : ℝ≥0∞)) (by fun_prop) (by fun_prop)
    _ < ⊤ := by
        apply ENNReal.mul_lt_top eNNRealLtTop_2
        simp


theorem evalLeRange_2 (p : ℂ[X]) (z : ℂ) : ‖p.eval z‖ ≤
    (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) * (1 + ‖z‖) ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := by gcongr; linarith [norm_nonneg z]
      _ ≤ (1 + ‖z‖) ^ p.natDegree := by
        apply pow_le_pow_right₀ (by linarith [norm_nonneg z])
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem minLeW_2 {u d w : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hWLeD : d ≤ w) (hwu : u ≤ w) :
    min u 1 / 2 * (1 + d) ≤ w := by
  rcases le_total d 1 with h | h
  · have : min u 1 ≤ u := min_le_left _ _
    have : 0 ≤ min u 1 := le_min hu zero_le_one
    nlinarith
  · have : min u 1 ≤ 1 := min_le_right _ _
    have : 0 ≤ min u 1 := le_min hu zero_le_one
    nlinarith

theorem gEqPowerSeries (G : ℂ[X]) (hG : G.roots.Nodup) :
    G = C G.leadingCoeff * ∏ r ∈ G.roots.toFinset, (X - C r) := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hG]

theorem modularFormEqPolynomial (G : ℂ[X]) (hG : G.roots.Nodup) (z : ℂ) :
    ‖G.eval z‖ = ‖G.leadingCoeff‖ * ∏ r ∈ G.roots.toFinset, ‖z - r‖ := by
  conv_lhs => rw [gEqPowerSeries G hG]
  simp [eval_prod, norm_prod]

def rootsToFinset_3 (G : ℂ[X]) (r : ℂ) : ℝ := ∏ q ∈ G.roots.toFinset.erase r, (min (‖r - q‖ / 2) 1 / 2)

def bound (G p : ℂ[X]) (r : ℂ) : ℝ :=
  (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) ^ 2 * (1 + ‖r‖) ^ (2 * p.natDegree) /
    (‖G.leadingCoeff‖ * rootsToFinset_3 G r)

theorem valuePos_251 (G : ℂ[X]) (r : ℂ) : 0 < rootsToFinset_3 G r := by
  unfold rootsToFinset_3
  refine Finset.prod_pos fun q hq => ?_
  have : r - q ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm
  have : 0 < ‖r - q‖ := norm_pos_iff.mpr this
  positivity

theorem finrankNonneg (G p : ℂ[X]) (r : ℂ) : 0 ≤ bound G p r := by
  unfold bound
  have := (valuePos_251 G r).le
  positivity

theorem evalLeRoots (G p : ℂ[X]) (hG : G.roots.Nodup) (hdegImpl : 2 * p.natDegree + 4 ≤ G.natDegree)
    (z : ℂ) (hz : G.eval z ≠ 0) :
    ‖p.eval z‖ ^ 2 / ‖G.eval z‖ ≤
      ∑ r ∈ G.roots.toFinset, bound G p r * (1 / (‖z - r‖ * (1 + ‖z - r‖) ^ 3)) := by
  set s := G.roots.toFinset with hs_defImpl
  have hcard : s.card = G.natDegree := by
    rw [hs_defImpl, Multiset.toFinset_card_of_nodup hG, IsAlgClosed.card_roots_eq_natDegree]
  have hNeInProof : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hminImpl⟩ := s.exists_min_image (fun r => ‖z - r‖) hNeInProof
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp at hz
  set d := ‖z - i‖ with hSubEqD
  have hd : 0 < d := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    rintro rfl
    exact hz ((mem_roots hG0Impl).mp (Multiset.mem_toFinset.mp hi))
  set m := p.natDegree
  set P := ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖
  set a := ‖G.leadingCoeff‖
  have ha : 0 < a := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hG0Impl)
  set κ := rootsToFinset_3 G i
  have hκ : 0 < κ := valuePos_251 G i
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfac : ∀ q ∈ s.erase i, min (‖i - q‖ / 2) 1 / 2 * (1 + d) ≤ ‖z - q‖ := by
    intro q hq
    have h1 : d ≤ ‖z - q‖ := hminImpl q (Finset.mem_of_mem_erase hq)
    refine minLeW_2 (by positivity) hd.le h1 ?_
    have : ‖i - q‖ ≤ ‖i - z‖ + ‖z - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev i z] at this
    linarith
  have hprodImpl : κ * (1 + d) ^ (s.card - 1) ≤ ∏ q ∈ s.erase i, ‖z - q‖ := by
    calc κ * (1 + d) ^ (s.card - 1) = ∏ q ∈ s.erase i, (min (‖i - q‖ / 2) 1 / 2 * (1 + d)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi]
          rfl
      _ ≤ _ := Finset.prod_le_prod₀ (fun q _ => by positivity) hfac
  have mvPolynomialEval_42 : ‖G.eval z‖ = a * (d * ∏ q ∈ s.erase i, ‖z - q‖) := by
    rw [modularFormEqPolynomial G hG z, ← Finset.mul_prod_erase s _ hi]
  have hpz : ‖p.eval z‖ ≤ P * ((1 + ‖i‖) * (1 + d)) ^ m := by
    refine (evalLeRange_2 p z).trans ?_
    gcongr
    have : ‖z‖ ≤ ‖i‖ + d := by
      calc ‖z‖ = ‖i + (z - i)‖ := by congr 1; ring
        _ ≤ ‖i‖ + d := norm_add_le _ _
    nlinarith [norm_nonneg i]
  obtain ⟨e, he⟩ : ∃ e, s.card - 1 = 2 * m + 3 + e := ⟨s.card - 1 - (2 * m + 3), by omega⟩
  have hmainImpl : ‖p.eval z‖ ^ 2 / ‖G.eval z‖ ≤ bound G p i * (1 / (d * (1 + d) ^ 3)) := by
    rw [mvPolynomialEval_42]
    calc ‖p.eval z‖ ^ 2 / (a * (d * ∏ q ∈ s.erase i, ‖z - q‖))
        ≤ (P * ((1 + ‖i‖) * (1 + d)) ^ m) ^ 2 / (a * (d * (κ * (1 + d) ^ (s.card - 1)))) := by
          gcongr
      _ = bound G p i * (1 / (d * (1 + d) ^ 3)) / (1 + d) ^ e := by
          have hb : bound G p i = P ^ 2 * (1 + ‖i‖) ^ (2 * m) / (a * κ) := rfl
          rw [he, hb]
          simp only [mul_pow]
          field_simp
          ring
      _ ≤ bound G p i * (1 / (d * (1 + d) ^ 3)) := by
          apply div_le_self (mul_nonneg (finrankNonneg G p i) (by positivity))
          exact one_le_pow₀ (by linarith)
  refine hmainImpl.trans ?_
  exact Finset.single_le_sum (f := fun r => bound G p r * (1 / (‖z - r‖ * (1 + ‖z - r‖) ^ 3)))
    (fun r _ => mul_nonneg (finrankNonneg G p r) (by positivity)) hi

theorem topStrictBound_3 (G p : ℂ[X]) (hG : G.roots.Nodup) (hdegImpl : 2 * p.natDegree + 4 ≤ G.natDegree) :
    eNNRealLeMetric p G < ⊤ := by
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  set s := G.roots.toFinset
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ (s : Set ℂ) := by
    rw [ae_iff]
    simpa using s.finite_toSet.measure_zero volume
  unfold eNNRealLeMetric
  calc ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ
      ≤ ∫⁻ z : ℂ, ∑ r ∈ s, ENNReal.ofReal (bound G p r * (1 / (‖z - r‖ * (1 + ‖z - r‖) ^ 3))) := by
        refine lintegral_mono_ae (hae.mono fun z hz => ?_)
        have mvPolynomialEval_42 : G.eval z ≠ 0 := fun h =>
          hz (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hG0Impl).mpr h)))
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun r _ => mul_nonneg (finrankNonneg G p r) (by positivity))]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr mvPolynomialEval_42)]
        exact ENNReal.ofReal_le_ofReal (evalLeRoots G p hG hdegImpl z mvPolynomialEval_42)
    _ = ∑ r ∈ s, ∫⁻ z : ℂ, ENNReal.ofReal (bound G p r * (1 / (‖z - r‖ * (1 + ‖z - r‖) ^ 3))) := by
        rw [lintegral_finsetSum]
        intro r _
        fun_prop
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.mpr fun r _ => ?_
        rw [lintegral_sub_right_eq_self
          (fun z : ℂ => ENNReal.ofReal (bound G p r * (1 / (‖z‖ * (1 + ‖z‖) ^ 3)))) r]
        simp_rw [ENNReal.ofReal_mul (finrankNonneg G p r)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNNRealLtTop_4

theorem normBoundInProof_241 (c : ℕ) : ‖(c : ℂ)⁻¹‖ₑ ≤ (c : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp only [enorm_inv, ne_eq, Nat.cast_eq_zero, hc, not_false_eq_true]
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]

end SubalgebraIsFractionRingCondition_4

theorem nullAevalMap : SubalgebraIsFractionRingCondition_4 := by
  intro g G p hG hp
  obtain ⟨-, hsep, hNatDegreeIdentity_17, -⟩ := hG
  have hM := SubalgebraIsFractionRingCondition_4.topStrictBound_3 G p (nodup_roots hsep) (by omega)
  have evalEqNatDegree : ∀ c : ℕ, eNNRealLeMetric (C (c : ℂ)⁻¹ * p) G = ‖(c : ℂ)⁻¹‖ₑ ^ 2 * eNNRealLeMetric p G := by
    intro c
    unfold eNNRealLeMetric
    rw [← lintegral_const_mul' _ _ (by simp)]
    congr 1
    ext z
    rw [eval_mul, eval_C, enorm_mul, mul_pow, mul_div_assoc]
  have ht : Filter.Tendsto (fun c : ℕ => 4 * ((c : ℝ≥0∞)⁻¹ ^ 2 * eNNRealLeMetric p G)) Filter.atTop
      (nhds (4 * (0 ^ 2 * eNNRealLeMetric p G))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp))
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hM.ne)
    exact ((ENNReal.continuous_pow 2).tendsto 0).comp ENNReal.tendsto_inv_nat_nhds_zero
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with c hc
  rw [evalEqNatDegree]
  refine le_trans ?_ hc.le
  gcongr
  exact SubalgebraIsFractionRingCondition_4.normBoundInProof_241 c

end Arithmetic.MilnorWood.SharpnessExamples
