import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace TopologicalSpaceT2SpaceCondition

def cardEqLinearMap (w : ℂ) : ℝ := ‖w‖⁻¹ * ((1 + ‖w‖) ^ 2)⁻¹

lemma valueNonneg_397 (w : ℂ) : 0 ≤ cardEqLinearMap w := by unfold cardEqLinearMap; positivity

lemma measurableInProof_37 : Measurable cardEqLinearMap := by unfold cardEqLinearMap; fun_prop

lemma integrableInProof_17 : Integrable cardEqLinearMap := by
  have hm : AEStronglyMeasurable cardEqLinearMap volume := measurableInProof_37.aestronglyMeasurable
  have hball : IntegrableOn cardEqLinearMap (Metric.ball (0 : ℂ) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp)
      (by simp) ?_ hm
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (valueNonneg_397 w), Real.rpow_neg_one, one_mul]
    unfold cardEqLinearMap
    refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ ?_)
    exact one_le_pow₀ (by linarith [norm_nonneg w])
  have hout : IntegrableOn cardEqLinearMap (Metric.ball (0 : ℂ) 1)ᶜ := by
    have hi := ((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
      (by simp; norm_num)).const_mul 2).integrableOn (s := (Metric.ball (0 : ℂ) 1)ᶜ)
    refine Integrable.mono' hi hm.restrict ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
    have h1 : 1 ≤ ‖w‖ := by simpa using hw
    have h3 : (1 + ‖w‖) ^ (-(3 : ℝ)) = 1 / (1 + ‖w‖) ^ 3 := by
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    rw [Real.norm_of_nonneg (valueNonneg_397 w), h3]
    unfold cardEqLinearMap
    rw [← mul_inv, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (1 + ‖w‖)) (sub_nonneg.2 h1)]
  have := hball.union hout
  rwa [Set.union_compl_self, integrableOn_univ] at this

lemma prodLeCard_23 (s : Finset ℂ) (hs : 3 ≤ s.card) (δ : ℝ) (hValueNonneg : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖) (z : ℂ) (hz : ∀ a ∈ s, z ≠ a) :
    (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ (δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, cardEqLinearMap (z - a) := by
  obtain ⟨i, hi, hminImpl⟩ := s.exists_min_image (fun a => ‖z - a‖) (Finset.card_pos.1 (by omega))
  set r := ‖z - i‖ with aevalCoeff_6
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hz i hi))
  have hfarImpl : ∀ a ∈ s.erase i, δ * (1 + r) / 2 ≤ ‖z - a‖ := by
    intro a ha
    obtain ⟨hai, hasImpl⟩ := Finset.mem_erase.1 ha
    have h1 : r ≤ ‖z - a‖ := hminImpl a hasImpl
    have h2 : 2 * δ ≤ ‖a - i‖ := hsep a hasImpl i hi hai
    have h3 : ‖a - i‖ ≤ r + ‖z - a‖ := by
      calc ‖a - i‖ = ‖(z - i) - (z - a)‖ := by ring_nf
        _ ≤ ‖z - i‖ + ‖z - a‖ := norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hr.le]
  set m := s.card - 1 with hm
  have hm2Impl : 2 ≤ m := by omega
  have hprodImpl : (δ * (1 + r) / 2) ^ m ≤ ∏ a ∈ s.erase i, ‖z - a‖ := by
    rw [hm, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hfarImpl
  have hpowImpl : (δ / 2) ^ m * (1 + r) ^ 2 ≤ (δ * (1 + r) / 2) ^ m := by
    rw [show δ * (1 + r) / 2 = δ / 2 * (1 + r) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hm2Impl) (by positivity)
  have hsplit : ∏ a ∈ s, ‖z - a‖ = r * ∏ a ∈ s.erase i, ‖z - a‖ :=
    (Finset.mul_prod_erase s (fun a => ‖z - a‖) hi).symm
  have hlowImpl : (δ / 2) ^ m * (r * (1 + r) ^ 2) ≤ ∏ a ∈ s, ‖z - a‖ := by
    rw [hsplit]
    calc (δ / 2) ^ m * (r * (1 + r) ^ 2) = r * ((δ / 2) ^ m * (1 + r) ^ 2) := by ring
      _ ≤ r * ∏ a ∈ s.erase i, ‖z - a‖ :=
        mul_le_mul_of_nonneg_left (hpowImpl.trans hprodImpl) hr.le
  calc (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ ((δ / 2) ^ m * (r * (1 + r) ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) hlowImpl
    _ = (δ / 2)⁻¹ ^ m * cardEqLinearMap (z - i) := by
        unfold cardEqLinearMap; rw [← aevalCoeff_6, mul_inv, mul_inv, inv_pow]
    _ ≤ (δ / 2)⁻¹ ^ m * ∑ a ∈ s, cardEqLinearMap (z - a) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun a => cardEqLinearMap (z - a)) (fun a _ => valueNonneg_397 _) hi)
          (by positivity)

lemma existsMonicEvalEval (s : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ s.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
    simp [h] at this
  · obtain ⟨p, hp, hPowIdentity_31⟩ := s.offDiag.exists_min_image (fun p => ‖p.1 - p.2‖) h
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.1 hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    refine ⟨min 1 (‖p.1 - p.2‖ / 2), by positivity, min_le_left _ _, fun a ha b hb hab => ?_⟩
    have := hPowIdentity_31 (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
    have := min_le_right 1 (‖p.1 - p.2‖ / 2)
    simp only at *
    linarith

end TopologicalSpaceT2SpaceCondition

theorem unfoldLintegralConstMul : TopologicalSpaceT2SpaceCondition := by
  refine ⟨fun c p G _ => ?_, fun G hG hdegImpl => ?_⟩
  · unfold eNNRealLeMetric
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    simp only [eval_mul, eval_C, enorm_mul, mul_pow]
    exact mul_div_assoc _ _ _
  · have hG0Impl : G ≠ 0 := by rintro rfl; simp at hdegImpl
    set s := G.roots.toFinset   with hs_defImpl
    have hnd : G.roots.Nodup    := nodup_roots hG
    have hvalImpl : s.val = G.roots := by rw [hs_defImpl, Multiset.toFinset_val, hnd.dedup]
    have hcard : s.card = G.natDegree := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, ← hvalImpl]; rfl
    have heval : ∀ z, G.eval z = G.leadingCoeff * ∏ a ∈ s, (z - a) := by
      intro z
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G)
        IsAlgClosed.card_roots_eq_natDegree]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod,
        hvalImpl]
      simp
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0Impl
    obtain ⟨δ, hValueNonneg, hδ1, hsep⟩ := TopologicalSpaceT2SpaceCondition.existsMonicEvalEval s
    set K := ‖G.leadingCoeff‖⁻¹ * (δ / 2)⁻¹ ^ (s.card - 1)
    have hint : Integrable (fun z => K * ∑ a ∈ s, TopologicalSpaceT2SpaceCondition.cardEqLinearMap (z - a)) :=
      (integrable_finsetSum s fun a _ => TopologicalSpaceT2SpaceCondition.integrableInProof_17.comp_sub_right a).const_mul K
    have mvPolynomialInProof_1019 : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := by
      rw [ae_iff]; simpa using (s.finite_toSet.measure_zero volume)
    unfold eNNRealLeMetric
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [mvPolynomialInProof_1019] with z hz
    have hz' : ∀ a ∈ s, z ≠ a := fun a ha h => hz (h ▸ ha)
    have hNeInProof : ∏ a ∈ s, ‖z - a‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz' a ha))
    have mvPolynomialEval_42 : ‖G.eval z‖ = ‖G.leadingCoeff‖ * ∏ a ∈ s, ‖z - a‖ := by
      rw [heval, norm_mul, norm_prod]
    have hpos : 0 < ‖G.eval z‖ := by
      rw [mvPolynomialEval_42]; exact mul_pos (norm_pos_iff.2 hlc) (lt_of_le_of_ne (by positivity) hNeInProof.symm)
    rw [eval_one, enorm_one, one_pow, one_div, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mvPolynomialEval_42, mul_inv]
    have := TopologicalSpaceT2SpaceCondition.prodLeCard_23 s (by omega) δ hValueNonneg hδ1 hsep z hz'
    calc ‖G.leadingCoeff‖⁻¹ * (∏ a ∈ s, ‖z - a‖)⁻¹
        ≤ ‖G.leadingCoeff‖⁻¹ * ((δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, TopologicalSpaceT2SpaceCondition.cardEqLinearMap (z - a)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * ∑ a ∈ s, TopologicalSpaceT2SpaceCondition.cardEqLinearMap (z - a) := by ring

end Arithmetic.MilnorWood.SharpnessExamples
