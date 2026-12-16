module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

namespace IntegralZeroMeasureRestrictEmptyTheory

theorem ioiLeOne_2 {a : ℝ → ℝ≥0} (h1 : ∀ μ, a μ ≤ 1) {lo hi : ℝ}
    (hlo : 1 ≤ lo) (hhi : hi ≤ 19 / 10 * lo) (hs : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 := by
  have hsub : Set.Icc lo hi ⊆ Set.Ioi 0 := fun μ hμ => lt_of_lt_of_le (by linarith) hμ.1
  have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
    exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
      (ne_of_gt (lt_of_lt_of_le (by linarith) hμ.1))).integrableOn_Icc
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (mul_nonneg (a μ).2 (a μ).2) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          by_cases h : a μ = 0
          · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hsub hx))) μ
          · dsimp only
            rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs μ h)]
            have ha1Impl : (a μ : ℝ) ≤ 1 := by exact_mod_cast h1 μ
            rw [div_eq_mul_inv]
            calc (a μ : ℝ) * a μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul ha1Impl ha1Impl (a μ).2 zero_le_one) (inv_nonneg.2 (le_of_lt hμ))
              _ = μ⁻¹ := by ring
    _ = ∫ μ in Set.Icc lo hi, μ⁻¹ := by
        rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub]
    _ ≤ 1 := by
        rcases le_or_gt lo hi with hlh | hlh
        · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlh,
            integral_inv_of_pos (by linarith) (by linarith)]
          have hq : 0 < hi / lo := div_pos (by linarith) (by linarith)
          have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith [Real.log_le_sub_one_of_pos hq]
        · rw [Set.Icc_eq_empty (not_le.2 hlh), Measure.restrict_empty, integral_zero_measure]
          norm_num

theorem rangeIoiLeM_3 {n m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 1 ≤ lo) (hhi : hi ≤ 19 / 10 * lo) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    rangeIoi n a a ≤ m := by
  unfold rangeIoi
  have hj : ∀ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤
      if j < m then (1 : ℝ) else 0 := by
    intro j _
    split_ifs with hjm
    · exact ioiLeOne_2 (h1 j) hlo hhi (hs j)
    · have h0 : a j = 0 := ha.2.2.2 j (not_lt.1 hjm)
      simp [h0]
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
      ≤ ∑ j ∈ Finset.range n, if j < m then (1 : ℝ) else 0 := Finset.sum_le_sum hj
    _ = ((Finset.range n).filter (· < m)).card := by rw [Finset.sum_boole]
    _ ≤ m := by
        have : (Finset.range n).filter (· < m) ⊆ Finset.range m := fun j hj => by
          simp only [Finset.mem_filter] at hj
          exact Finset.mem_range.2 hj.2
        exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le

theorem integrableGtVolume_4 {a : ℝ → ℝ≥0} (hm : Measurable a) (h1 : ∀ μ, a μ ≤ 1) {lo hi : ℝ}
    (hs : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    Integrable (fun μ => (a μ : ℝ)) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Icc lo hi).indicator fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_const (by simp) ).integrable_indicator measurableSet_Icc).restrict
  refine hg.mono' hm.coe_nnreal_real.aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h : a μ = 0
  · simp only [h, NNReal.coe_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs μ h), Real.norm_eq_abs,
      NNReal.abs_eq]
    exact_mod_cast h1 μ

end IntegralZeroMeasureRestrictEmptyTheory

theorem rangeIoiLeCard {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4]
    [Fintype σ] [DecidableEq σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {H : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H) {lo hi : ℝ}
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hhi : hi ≤ 19 / 10 * lo) :
    rangeIoi_4 sc.n st ≤ Fintype.card σ * m ∧ 0 ≤ rangeIoi_10 e sc.n st ∧ (Fintype.card Pl : ℝ) ≤ Fintype.card σ ∧
      ∀ α, (m : ℝ) * Real.log 2 + 1 ≤ Real.log (Q α) := by
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.oneLtHaveIMem
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rangeIoi_4
    calc ∑ α, rangeIoi sc.n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ =>
          IntegralZeroMeasureRestrictEmptyTheory.rangeIoiLeM_3 (hC.of_applyInProof α) (hC.le_one α) hlo hhi (hs α)
      _ = Fintype.card σ * m := by simp
  · unfold rangeIoi_10
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold rangeIoi_8
    refine Finset.sum_le_sum fun j _ => integral_mono
      (IntegralZeroMeasureRestrictEmptyTheory.integrableGtVolume_4 ((hC.of_applyInProof _).1 j) (hC.le_one _ j) (hs _ j))
      (IntegralZeroMeasureRestrictEmptyTheory.integrableGtVolume_4 ((hC.of_applyInProof _).1 j) (hC.le_one _ j) (hs _ j)) fun μ => ?_
    exact_mod_cast (hC.finsuppEqAdd π j μ).1
  · have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (by omega : Fintype.card Pl ≤ Fintype.card σ)
  · intro α
    have isPreconnectedInProof_12 : (2 : ℝ) ≤ sc.T ^ c := le_trans hT2Impl (le_self_pow₀ (by linarith) (by omega))
    have hq2Impl : (2 : ℝ) ^ m ≤ (q₀ : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hC.prime.two_le) m
    have hQ : (2 : ℝ) ^ m * 4 ≤ Q α := by
      have hN := hC.posCardLe α
      have hQ' := hC.hLe_4 α
      have h4 : (4 : ℝ) ≤ sc.T ^ c * sc.T ^ c := by nlinarith
      have hqm : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
      calc (2 : ℝ) ^ m * 4 ≤ (q₀ : ℝ) ^ m * (sc.T ^ c * sc.T ^ c) :=
            mul_le_mul hq2Impl h4 (by norm_num) hqm
        _ = (q₀ : ℝ) ^ m * sc.T ^ c * sc.T ^ c := by ring
        _ ≤ (N α : ℝ) * sc.T ^ c := mul_le_mul_of_nonneg_right hN (by positivity)
        _ ≤ Q α := hQ'
    have differentiableOnEqExp := Real.log_le_log (by positivity) hQ
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at differentiableOnEqExp
    have := Real.log_two_gt_d9
    push_cast at differentiableOnEqExp
    linarith

theorem powEqLog_3 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {Q N : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (h : IsUniformLocal (pairVariables B' Z)) :
    radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 = ∑ α, Real.log (Q α) := by
  rw [radius_sq_entropyFiltration_eq_entropy (submoduleSubmoduleHA h).1, IsUniformLocal.H (submoduleSubmoduleHA h), Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (Q α))]

theorem locEqMeasure {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] (Z : MixedSampleSpace → Box N) (hZImpl : IsUniformLocal Z) : ∃ B' : MixedSampleSpace → Box Q, IsUniformLocal (pairVariables B' Z) := by
  obtain ⟨E, hE, overIndep_2⟩ := isRatLeSqrt (Box Q) hZImpl.1
  exact ⟨E, indepIff.2 ⟨hE, hZImpl, overIndep_2⟩⟩

end ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory
