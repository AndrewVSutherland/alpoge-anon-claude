module

public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorToNNReal

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

theorem lamNonneg_3 {subMembership : ℝ≥0} (hlev : 0 < subMembership) {b : ℝ} (hb : 0 < b) {𝒥 U : Set ℝ} (hU : MeasurableSet U)
    (hUsubImpl : U ⊆ Set.Ioc b (subMembership : ℝ)) (hUInclusion_3 : U ⊆ 𝒥) {e : Fin 3 → ℤ}
    (he : ∀ μ ∈ U, ev (μ / subMembership) = e ∧ 0 < matrixInProof_16 (μ / subMembership)) {e' : Fin 3 → ℕ} {δ : ℕ}
    (heImpl : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * (δ : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ))
    (P submoduleInProof_35 : ℝ) (hNBound_4 : 0 ≤ submoduleInProof_35) :
    (subMembership : ℝ) * P * (∫ μ in U, 1 / μ) + submoduleInProof_35 * subMembership * (∫ μ in U, matrixInProof_16 (μ / subMembership) / μ) ≤
      (∑ v, ((P + submoduleInProof_35) / 2 * (∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) +
          (P - submoduleInProof_35) / 2 * (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ))) -
        δ * (submoduleInProof_35 * (∫ μ in U, μ / μ)) := by
  classical
  have hL0Impl : (0 : ℝ) < subMembership := by exact_mod_cast hlev
  have halImpl : ∀ v, 0 ≤ coeffGt v := fun v => by fin_cases v <;> norm_num [coeffGt, A]
  have hCoeffGtIdentity_2 : ∑ v, coeffGt v = 2 := by norm_num [coeffGt, A, Fin.sum_univ_three]
  have hpos : ∀ μ ∈ U, 0 < μ := fun μ hμ => hb.trans (hUsubImpl hμ).1
  have hUI : U ⊆ Set.Icc b (subMembership : ℝ) := fun μ hμ => ⟨(hUsubImpl hμ).1.le, (hUsubImpl hμ).2⟩
  have hNeInProof : ∀ x ∈ Set.Icc b (subMembership : ℝ), x ≠ 0 := fun x hx => (hb.trans_le hx.1).ne'
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc b (subMembership : ℝ)) → IntegrableOn g U :=
    fun g hg => (hg.integrableOn_compact isCompact_Icc).mono_set hUI
  have hcap : ∀ v, Set.EqOn (fun μ => (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [indicatorMin_2, Set.indicator_of_mem (hUInclusion_3 hμ), NNReal.coe_min, NNReal.coe_mul,
      Real.coe_toNNReal _ (halImpl v), Real.coe_toNNReal _ hk]
  have hrestImpl : ∀ v, Set.EqOn (fun μ => (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)
      (fun μ => max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 / μ) U := by
    intro v μ hμ
    have hk : (0 : ℝ) ≤ (e' v : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (hpos μ hμ).le
    simp only [indicatorToNNReal_3, Set.indicator_of_mem (hUInclusion_3 hμ), NNReal.coe_sub_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (halImpl v), Real.coe_toNNReal _ hk]
  have hCastSuccIdentity : Set.EqOn (fun μ => matrixInProof_16 (μ / subMembership) / μ)
      (fun μ => (μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ|) / subMembership / 2 / μ) U := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := he μ hμ
    have hm : (subMembership : ℝ) * (μ / subMembership) = μ := by field_simp
    have hx : μ / subMembership - ∑ v, |coeffGt v - (e v : ℝ) * (μ / subMembership)| = (μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ|) / subMembership := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ = subMembership * (coeffGt v - (e v : ℝ) * (μ / subMembership)) by
          rw [mul_sub, mul_left_comm, hm], abs_mul, abs_of_pos hL0Impl, eq_div_iff hL0Impl.ne']
      ring
    have ht : 0 < μ / subMembership - ∑ v, |coeffGt v - (e v : ℝ) * (μ / subMembership)| := by
      unfold matrixInProof_16 at h2
      rw [h1] at h2
      by_contra hc
      push_neg at hc
      rw [max_eq_left hc] at h2
      norm_num at h2
    show matrixInProof_16 (μ / subMembership) / μ = (μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ|) / subMembership / 2 / μ
    unfold matrixInProof_16
    rw [h1, max_eq_right ht.le, hx]
  have hptImpl : ∀ μ ∈ U, μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ ≤ ∑ v, (min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0) := by
    intro μ hμ
    have hμ0 := hpos μ hμ
    have hs : (∑ v, (e v : ℝ)) + 2 * (δ : ℝ) + 1 ≤ 2 * ∑ v, (e' v : ℝ) := by exact_mod_cast hsum
    have key : ∀ v, 2 * ((e' v : ℝ) * μ) - (e v : ℝ) * μ - |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ| ≤
        min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 := by
      intro v
      have h1 := le_abs_self ((subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ)
      have h2 := neg_abs_le ((subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ)
      have h3 : (e' v : ℝ) * μ ≤ (e v : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast heImpl v) hμ0.le
      rcases le_total ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    have hk := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v
    have hm := mul_le_mul_of_nonneg_right hs hμ0.le
    simp only [Fin.sum_univ_three] at hk hm ⊢
    nlinarith [hk, hm]
  have hA : ∀ v, (∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = subMembership * coeffGt v * ∫ μ in U, 1 / μ := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (hrestImpl v), ← integral_add,
      ← integral_const_mul]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      have hmm : min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) + max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 = subMembership * coeffGt v := by
        rcases le_total ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) with h | h
        · have h1 := min_eq_left h
          have h2 := max_eq_right (show (subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ ≤ 0 by linarith)
          linarith
        · have h1 := min_eq_right h
          have h2 := max_eq_left (show (0 : ℝ) ≤ (subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ by linarith)
          linarith
      show min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) / μ + max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 / μ = subMembership * coeffGt v * (1 / μ)
      rw [← add_div, hmm, mul_one_div]
    · exact hint _ (by fun_prop (disch := exact hNeInProof))
    · exact hint _ (by fun_prop (disch := exact hNeInProof))
  have hPolynomialIdentity_7 : ∑ v, ((∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) + (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = 2 * subMembership * ∫ μ in U, 1 / μ := by
    rw [Finset.sum_congr rfl fun v _ => hA v, ← Finset.sum_mul, ← Finset.mul_sum, hCoeffGtIdentity_2]
    ring
  have hvImpl : ∀ v, (∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) = ∫ μ in U, (min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) / μ - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 / μ) := by
    intro v
    rw [setIntegral_congr_fun hU (hcap v), setIntegral_congr_fun hU (hrestImpl v)]
    exact (integral_sub (hint _ (by fun_prop (disch := exact hNeInProof))) (hint _ (by fun_prop (disch := exact hNeInProof)))).symm
  have hR : ∑ v, ((∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) = ∫ μ in U, (∑ v, (min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0)) / μ := by
    rw [Finset.sum_congr rfl fun v _ => hvImpl v, ← integral_finset_sum]
    · refine setIntegral_congr_fun hU fun μ _ => ?_
      show ∑ v, (min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) / μ - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0 / μ) = (∑ v, (min ((subMembership : ℝ) * coeffGt v) ((e' v : ℝ) * μ) - max ((subMembership : ℝ) * coeffGt v - (e' v : ℝ) * μ) 0)) / μ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => (sub_div _ _ _).symm
    · intro v _
      exact hint _ (by fun_prop (disch := exact hNeInProof))
  have hB : 2 * (subMembership : ℝ) * (∫ μ in U, matrixInProof_16 (μ / subMembership) / μ) + 2 * (δ : ℝ) * (∫ μ in U, μ / μ) ≤
      ∑ v, ((∫ μ in U, (indicatorMin_2 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ) - (∫ μ in U, (indicatorToNNReal_3 (subMembership * (coeffGt v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ)) := by
    rw [hR, setIntegral_congr_fun hU hCastSuccIdentity, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine setIntegral_mono_on (hint _ (by fun_prop (disch := exact hNeInProof))) (hint _ (by fun_prop (disch := exact hNeInProof))) hU fun μ hμ => ?_
      have hμ0 := hpos μ hμ
      have hAevalDistinct_8 : μ ≠ 0 := hμ0.ne'
      have hIndexNeSubgroup : (subMembership : ℝ) ≠ 0 := hL0Impl.ne'
      have heq : 2 * (subMembership : ℝ) * ((μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ|) / subMembership / 2 / μ) + 2 * (δ : ℝ) * (μ / μ) =
          (μ - ∑ v, |(subMembership : ℝ) * coeffGt v - (e v : ℝ) * μ| + 2 * (δ : ℝ) * μ) / μ := by
        field_simp
      exact heq.trans_le (div_le_div_of_nonneg_right (hptImpl μ hμ) hμ0.le)
    · exact hint _ (by fun_prop (disch := exact hNeInProof))
    · exact hint _ (by fun_prop (disch := exact hNeInProof))
  have alg : ∀ (SubDegCondition expSymElim LiftSubringCondition : ℝ) (toSubringIff idealAddSubmonoid : Fin 3 → ℝ), ∑ v, (toSubringIff v + idealAddSubmonoid v) = 2 * subMembership * SubDegCondition →
      2 * (subMembership : ℝ) * LiftSubringCondition + 2 * (δ : ℝ) * expSymElim ≤ ∑ v, (toSubringIff v - idealAddSubmonoid v) →
      (subMembership : ℝ) * P * SubDegCondition + submoduleInProof_35 * subMembership * LiftSubringCondition ≤
        (∑ v, ((P + submoduleInProof_35) / 2 * toSubringIff v + (P - submoduleInProof_35) / 2 * idealAddSubmonoid v)) - δ * (submoduleInProof_35 * expSymElim) := by
    intro SubDegCondition expSymElim LiftSubringCondition toSubringIff idealAddSubmonoid h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 hNBound_4
    have h4 : P * ∑ v, (toSubringIff v + idealAddSubmonoid v) = P * (2 * subMembership * SubDegCondition) := by rw [h1]
    simp only [Fin.sum_univ_three] at h3 h4 ⊢
    linarith
  exact alg _ _ _ _ _ hPolynomialIdentity_7 hB


end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
