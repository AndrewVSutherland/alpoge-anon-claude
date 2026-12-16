module
public import P.GaloisPrimeEstimates.DepthProfiles.MaxLog

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a infinitePlaceInProof B top : ℝ}

private theorem integrableOnIoc_3 {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem measurableInProof_32 : Measurable regularizedInv := by
  unfold regularizedInv
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurableDepth_2 {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integralEqMul_6 {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, regularizedInv (ν / c) = c * regularizedLog (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := regularizedInv) hc.ne', zero_div, smul_eq_mul]
  rfl

structure TopRLeMonotoneOnDepthData (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  hRBound : 1 / 2 ≤ r
  r_le : r ≤ 2
  hValueNonneg_15 : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  fMembership_6 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  hMulBound_19 : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  hAddBound_11 : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  hMonotoneOnGtIci : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  measurableInProof_10 : Measurable F
  antitoneInProof_10 : Antitone t
  hValueNonneg_17 : ∀ μ, 0 ≤ t μ
  wLeV : ∀ μ, t μ ≤ n
  hValueEqZero_9 : ∀ μ, top ≤ μ → t μ = 0
  icc_6 : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  hValuePos_20 : 0 < j₀
  hMulBound_16 : j₀ ≤ r * a
  hPowLeExp : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem monotoneOnDepth {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : TopRLeMonotoneOnDepthData r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have hLtOfLtOfLeIdentity_19 : 0 < vr := lt_of_lt_of_le one_pos h.hPowLeExp
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.hValueEqZero_9 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' hLtOfLtOfLeIdentity_19.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.hValueNonneg_15 _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.hValueEqZero_9 _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' hLtOfLtOfLeIdentity_19.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.hValueNonneg_15 _ h'')]
      exact h.hMonotoneOnGtIci (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.hValueNonneg_17 (vr * μ)]) (h.hValueNonneg_15 _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.hValueNonneg_15 _ le_rfl)
        _ ≤ μ' * F μ' := h.hMonotoneOnGtIci (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.antitoneInProof_10 (mul_le_mul_of_nonneg_left hle hLtOfLtOfLeIdentity_19.le)
    linarith

theorem depthLeMul_2 {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : TopRLeMonotoneOnDepthData r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, hABound_4⟩ := hμ
  have hFtImpl : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.icc_6 _ ⟨hj, hABound_4⟩
    · rw [max_eq_right hj]
      exact le_trans (h.icc_6 _ ⟨le_rfl, h.hMulBound_16⟩) (h.antitoneInProof_10 hj)
  have htv : t (vr * μ) ≤ t μ := h.antitoneInProof_10 (le_mul_of_one_le_left hμ0.le h.hPowLeExp)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem depthNonneg {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : TopRLeMonotoneOnDepthData r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.hValueNonneg_15 _ hmax
  have hmaxle : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.hValueNonneg_17 (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hmaxle hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.fMembership_6 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hmaxle hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.hMulBound_19 _ hmax

theorem infinitePlaceLeDepth (h : ∀ α, TopRLeMonotoneOnDepthData (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (hInfinitePlaceLeOne : infinitePlaceInProof * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinitePlaceInProof + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * infinitePlaceInProof * (regularizedInv (μ / w) - regularizedInv (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hMulLeAdd : 0 < j₀ := (h α₀).hValuePos_20
  have hLtOfLtOfLeIdentity_19 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).hPowLeExp
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).hRBound
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have inlInr : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have hCardEqCardLeUniv : 0 ≤ S * infinitePlaceInProof := mul_nonneg hS0 hInfinitePlaceNonneg
  have hPowerSeriesIdentity_7 : S * infinitePlaceInProof * (12 * (j₀ / w)) ≤ 12 * S := by
    have : infinitePlaceInProof * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact hInfinitePlaceLeOne
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have hMulEqMulPos_6 : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ hMulEqMulPos_6.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).hAddBound_11 _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).hRBound]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hLeMaxRightIdentity_32 := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * infinitePlaceInProof * regularizedInv (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).wLeV _) (hr0 α).le
      have hG := mulLeMax_11 (div_pos (mul_pos hLtOfLtOfLeIdentity_19 hμ) hw)
      have h6Impl : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * infinitePlaceInProof * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * infinitePlaceInProof * (6 * (vr * μ / w)) ≤ S * infinitePlaceInProof * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * infinitePlaceInProof * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hPowerSeriesIdentity_7
      have h8Impl := mul_le_mul_of_nonneg_left hG hCardEqCardLeUniv
      linarith
  have hG' : S * infinitePlaceInProof * regularizedInv (μ / w) - 12 * S ≤ S * infinitePlaceInProof * regularizedInv (μ' / w) := by
    by_cases hc2Impl : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left hc2Impl]
      linarith
    · push_neg at hc2Impl
      rw [hμ', max_eq_right hc2Impl.le]
      have hG1Impl := mulLeMax_11 (div_pos (mul_pos two_pos hMulLeAdd) hw)
      have hG2Impl := divLeIffLeOrGtLe (div_pos hμ hw)
      have h8Impl := mul_le_mul_of_nonneg_left hG1Impl hCardEqCardLeUniv
      have h9Impl := mul_le_mul_of_nonneg_left hG2Impl hCardEqCardLeUniv
      have h10Impl : S * infinitePlaceInProof * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * infinitePlaceInProof * (6 * (2 * j₀ / w)) = S * infinitePlaceInProof * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hPowerSeriesIdentity_7
      linarith
  nlinarith

theorem infinitePlaceLeIoc (h : ∀ α, TopRLeMonotoneOnDepthData (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (hInfinitePlaceLeOne : infinitePlaceInProof * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinitePlaceInProof + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * infinitePlaceInProof * a * (regularizedLog (m ^ 2 / P) / m ^ 2 -
        regularizedLog (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hLtOfLtOfLeIdentity_19 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).hPowLeExp
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).hRBound
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0Impl : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have hCardEqCardLeUniv : 0 ≤ (∑ α, r α) * infinitePlaceInProof := mul_nonneg hS0 hInfinitePlaceNonneg
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le hb0Impl.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((measurableDepth_2 (h α).measurableInProof_10 (h α).antitoneInProof_10 j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine integrableOnIoc_3 (C := r α * m) (hgm α) fun ν hν => ?_
    have hZModIdentity_19 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := depthNonneg (h α) hZModIdentity_19
    have hq0Impl : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 hZModIdentity_19.le
    have hq1Impl : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ hZModIdentity_19]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le hq0Impl)]
    exact mul_le_mul_of_nonneg_left hq1Impl (hr0 α).le
  have subgroupInProof_13 : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |regularizedInv (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (valueNonneg_103 hpos)]
    exact divLeIffLeOrGtLe hpos
  have hLe_48 : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => regularizedInv (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0Impl.le).2
      (integrableOnIoc_3 (measurableInProof_32.comp
        ((measurable_const.mul measurable_id).div_const w)) (subgroupInProof_13 k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * infinitePlaceInProof * (regularizedInv (1 * ν / w) - regularizedInv (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have isIntegralInProof_182 : IntervalIntegrable L volume 0 (a / P) :=
    (((hLe_48 1 one_pos).sub (hLe_48 vr hLtOfLtOfLeIdentity_19)).const_mul _).sub intervalIntegrable_const
  have hArithmeticIdentity_7 : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * infinitePlaceInProof * (w * regularizedLog (a / P / w) -
      (w / vr) * regularizedLog (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((hLe_48 1 one_pos).sub (hLe_48 vr hLtOfLtOfLeIdentity_19)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hLe_48 1 one_pos) (hLe_48 vr hLtOfLtOfLeIdentity_19), intervalIntegral.integral_const]
    simp only [e1, e2, integralEqMul_6 hw, integralEqMul_6 (div_pos hw hLtOfLtOfLeIdentity_19),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0Impl.le).1 isIntegralInProof_182)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := infinitePlaceLeDepth h hw hInfinitePlaceNonneg hInfinitePlaceLeOne hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le hb0Impl.le, hArithmeticIdentity_7, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have e3Impl : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have e4 : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [e3Impl, e4] at hmono
  have e5 : (∑ α, r α) * infinitePlaceInProof * a * (regularizedLog (m ^ 2 / P) / m ^ 2 -
        regularizedLog (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * infinitePlaceInProof * (w * regularizedLog (m ^ 2 / P) -
        (w / vr) * regularizedLog (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [e5]
  exact hmono

end ZeroFreeHalfPlane
