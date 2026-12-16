module
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.DepthProfiles.Depth
public import P.GaloisPrimeEstimates.DepthProfiles.IocBound
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework MeasureTheory

private theorem iEqJ_2 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    i = j := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.hValuePos.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.hValuePos_2.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem memIocExpLt {g : TendstoFinsetSumCondition} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) : g.β < μ := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le))
    _ < μ := hμ.1

private theorem iocInclusion {g : TendstoFinsetSumCondition} {i : ℕ} (hi : i < g.K) :
    g.tendstoGtElimDistinct i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨memIocExpLt hμ, ?_⟩
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ
  have hILeK : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hILeK g.hValuePos_2.le)) g.hValuePos.le)

private theorem existsIco (g : TendstoFinsetSumCondition) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.tendstoGtElimDistinct i := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have hExpIdentity_29 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [hExpIdentity_29] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [hExpIdentity_29] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc, hcast]
  rw [hExpIdentity_29]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem expMemAdd {g : TendstoFinsetSumCondition} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    Real.exp (L * g.η) * μ ∈ g.tendstoGtElimDistinct (i + L) := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem rangeIdentity_159 (g : TendstoFinsetSumCondition) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    ∑ j ∈ Finset.range g.K, c j * (g.tendstoGtElimDistinct j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.tendstoGtElimDistinct j := fun h => hj (iEqJ_2 h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem rangeEqZero_8 (g : TendstoFinsetSumCondition) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    ∑ j ∈ Finset.range g.K, c j * (g.tendstoGtElimDistinct j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem DepTauCardDepData.stepSubIdentity_2 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendstoGtElimDistinct i) : S.stepSub_3 μ = S.f i := by
  unfold DepTauCardDepData.stepSub_3
  exact rangeIdentity_159 g (fun j => (S.f j : ℝ)) hi hμ

private theorem DepTauCardDepData.stepSubEqZero_2 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    S.stepSub_3 μ = 0 := by
  unfold DepTauCardDepData.stepSub_3
  exact rangeEqZero_8 g (fun j => (S.f j : ℝ)) hμ

private theorem DepTauCardDepData.rangeIndicatorEqZero {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    S.rangeIndicator_5 μ = 0 := by
  unfold DepTauCardDepData.rangeIndicator_5
  exact rangeEqZero_8 g (fun j => (S.φ j : ℝ)) hμ

private theorem DepTauCardDepData.stepSubNonneg {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (μ : ℝ) : 0 ≤ S.stepSub_3 μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem DepTauCardDepData.rangeIndicatorNonneg_2 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (μ : ℝ) : 0 ≤ S.rangeIndicator_5 μ ∧ S.rangeIndicator_5 μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.unfoldSumEqSingleEq hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.hOneBound_4 i⟩
  · push Not at h
    rw [S.rangeIndicatorEqZero h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem DepTauCardDepData.measurableStepSub {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) : Measurable S.stepSub_3 := by
  unfold DepTauCardDepData.stepSub_3
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem DepTauCardDepData.measurableRangeIndicator {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) : Measurable S.rangeIndicator_5 := by
  unfold DepTauCardDepData.rangeIndicator_5
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem DepTauCardDepData.rangeIndicatorEqMin {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s = min (S.stepSub_3 μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.unfoldSumEqSingleEq hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.rangeIndicatorEqZero h, S.stepSubEqZero_2 h]
    simp [min_eq_left hs]

private theorem DepTauCardDepData.integrableOnGtRangeIndicator {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) :=
    (S.measurableRangeIndicator.mul ((S.measurableStepSub.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i := fun i hi h => hμ (iocInclusion hi h)
      rw [S.rangeIndicatorEqZero this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.hValuePos.trans hμ.1
    obtain ⟨h0, h1⟩ := S.rangeIndicatorNonneg_2 μ
    have hm0 : 0 ≤ min (S.stepSub_3 μ * μ) s := le_min (mul_nonneg (S.stepSubNonneg μ) hμ0.le) hs
    have hm1 : min (S.stepSub_3 μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.hValuePos hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem DepTauCardDepData.rangeIndicatorNonneg {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.rangeIndicatorNonneg_2 μ).1 (le_min (mul_nonneg (S.stepSubNonneg μ) hμ.le) hs)) hμ.le

private theorem TowerConstantsImpl.unfoldTowerConstantsEq {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct j) :
    t.rangeIndicator μ = t.finiteTypeEqSpec j := by
  unfold TowerConstantsImpl.rangeIndicator
  split_ifs with hle
  · exact absurd hle (not_le.mpr (memIocExpLt hμ))
  by_cases hj : j < g.K
  · exact rangeIdentity_159 g (fun i => (t.finiteTypeEqSpec i : ℝ)) hj hμ
  · rw [rangeEqZero_8 g _ (fun i hi h => hj (by rwa [iEqJ_2 h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem iocLeMvPolynomial {g : TendstoFinsetSumCondition} {L : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g L) {iA tA : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (hIABound : iA ≤ tA) (htA : tA ≤ g.K) (h1 : ∀ i, iA ≤ i → i < tA → finiteTypeEqSpec.finiteTypeEqSpec i = 1) (h0 : ∀ i, tA ≤ i → finiteTypeEqSpec.finiteTypeEqSpec i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : TopRLeMonotoneOnDepthData r finiteTypeEqSpec.n F finiteTypeEqSpec.rangeIndicator m c M j₀ vr a top)
    (hVrEqExp : vr = Real.exp (L * g.η)) (hMulLeAdd : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (tA * g.η))
    {P : ℕ} (hP : 2 ≤ P) (algebraMapInProof_158 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (hs : s = depth F finiteTypeEqSpec.rangeIndicator j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F finiteTypeEqSpec.rangeIndicator j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F finiteTypeEqSpec.rangeIndicator j₀ vr μ / μ) -
        4 * finiteTypeEqSpec.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.leRfl iA tA).mvPolynomialInProof_4 (r * a) s P + (finiteTypeEqSpec.cardBoundLeRfl iA).mvPolynomialInProof_4 (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have realInProof_46 : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (depthNonneg hD (div_pos realInProof_46 hP0)).1
    · rw [hs]
  have hexpImpl : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have hFLNePolynomial : ∀ i < g.K, ∀ μ ∈ g.tendstoGtElimDistinct i,
      (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ = if i < iA then (finiteTypeEqSpec.cardBound_2 i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [DepTauCardDepData.stepSubIdentity_2 _ hi hμ]
    by_cases h' : i < iA <;> simp [TowerConstantsImpl.cardBoundLeRfl, h']
  have hAlgebraMapEqAeval_2 : ∀ i < g.K, ∀ μ ∈ g.tendstoGtElimDistinct i,
      (g.leRfl iA tA).stepSub_3 μ = if iA ≤ i ∧ i < tA then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [DepTauCardDepData.stepSubIdentity_2 _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < tA <;> simp [TendstoFinsetSumCondition.leRfl, h']
  have hn1 : iA < tA → (1 : ℝ) ≤ finiteTypeEqSpec.n := by
    intro hlt
    have e2 : finiteTypeEqSpec.finiteTypeEqSpec iA ≤ finiteTypeEqSpec.finiteTypeEqSpec 0 := finiteTypeEqSpec.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (finiteTypeEqSpec.finiteTypeEqSpec 0 : ℝ)
    exact_mod_cast e2
  have hT0Impl : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.leRfl iA tA).stepSub_3 μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := h'
      rw [hAlgebraMapEqAeval_2 i hi μ hValuePos_29, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hValuePos_29
        exact hValuePos_29.1
      linarith [hexpImpl iA i hi1]
    · push Not at h'
      exact DepTauCardDepData.stepSubEqZero_2 _ h'
  have coefficientNormInProof : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.leRfl iA tA).stepSub_3 μ = 1 ∧
      (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, hi2Impl, hValuePos_29⟩ := existsIco g hlo (hhi.trans_eq hH)
    have hILeK : i < g.K := by omega
    rw [hAlgebraMapEqAeval_2 i hILeK μ hValuePos_29, hFLNePolynomial i hILeK μ hValuePos_29]
    simp [not_lt.mpr hi1, hi1, hi2Impl]
  have rEqZero : ∀ μ, 0 ≤ (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ := fun μ =>
    add_nonneg (DepTauCardDepData.stepSubNonneg _ μ) (DepTauCardDepData.stepSubNonneg _ μ)
  have hfnImpl : ∀ μ, (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ ≤ finiteTypeEqSpec.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := h'
      rw [hFLNePolynomial i hi μ hValuePos_29, hAlgebraMapEqAeval_2 i hi μ hValuePos_29]
      have complexInProof_14 : (finiteTypeEqSpec.cardBound_2 i : ℝ) ≤ finiteTypeEqSpec.n := by
        show (finiteTypeEqSpec.cardBound_2 i : ℝ) ≤ (finiteTypeEqSpec.finiteTypeEqSpec 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (finiteTypeEqSpec.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact complexInProof_14
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [DepTauCardDepData.stepSubEqZero_2 _ h', DepTauCardDepData.stepSubEqZero_2 _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ :=
    (DepTauCardDepData.measurableStepSub _).add (DepTauCardDepData.measurableStepSub _)
  have hValueEqZero_42 : ∀ μ < g.β, (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i := fun i _ h => absurd (memIocExpLt h) (not_lt.mpr hμ.le)
    rw [DepTauCardDepData.stepSubEqZero_2 _ h', DepTauCardDepData.stepSubEqZero_2 _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ = 1 := by
    intro μ hμ
    rw [(coefficientNormInProof μ hμ).1, (coefficientNormInProof μ hμ).2, zero_add]
  have hMulNonneg_5 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F finiteTypeEqSpec.rangeIndicator j₀ vr μ ∧
      depth F finiteTypeEqSpec.rangeIndicator j₀ vr μ ≤ μ * ((finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ) := by
    rintro μ ⟨hμ0, hArtinLSeriesNotMem⟩
    refine ⟨(depthNonneg hD hμ0).1, (depthLeMul_2 hD ⟨hμ0, hArtinLSeriesNotMem⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : finiteTypeEqSpec.rangeIndicator μ = finiteTypeEqSpec.n := by
        unfold TowerConstantsImpl.rangeIndicator
        rw [if_pos hμβ]
        rfl
      have hTvImpl : finiteTypeEqSpec.rangeIndicator (vr * μ) = finiteTypeEqSpec.n := by
        by_cases hvImpl : vr * μ ≤ g.β
        · unfold TowerConstantsImpl.rangeIndicator; rw [if_pos hvImpl]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [hVrEqExp]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, hjL, hj⟩ := existsIco g (a := 0) (b := L) (by simpa using not_le.mp hvImpl) hv'
          rw [TowerConstantsImpl.unfoldTowerConstantsEq finiteTypeEqSpec hj, finiteTypeEqSpec.flat j hjL]
          rfl
      rw [hTμ, hTvImpl, sub_self]
      exact rEqZero μ
    · obtain ⟨i, -, hi, hValuePos_29⟩ := existsIco g (a := 0) (b := tA) (by simpa using not_le.mp hμβ)
        (hArtinLSeriesNotMem.trans_eq hH)
      have hILeK : i < g.K := by omega
      rw [TowerConstantsImpl.unfoldTowerConstantsEq finiteTypeEqSpec hValuePos_29, hVrEqExp, TowerConstantsImpl.unfoldTowerConstantsEq finiteTypeEqSpec (expMemAdd L hValuePos_29), hFLNePolynomial i hILeK μ hValuePos_29,
        hAlgebraMapEqAeval_2 i hILeK μ hValuePos_29]
      by_cases hILtIA : i < iA
      · rw [if_pos hILtIA, if_neg (by omega), add_zero]; unfold TowerConstantsImpl.cardBound_2
        rw [Nat.cast_sub (finiteTypeEqSpec.anti (Nat.le_add_right i L))]
      · rw [if_neg hILtIA, if_pos ⟨not_lt.mp hILtIA, hi⟩, h1 i (not_lt.mp hILtIA) hi, h0 (i + L) (by omega)]
        norm_num
  have hHBound_2 : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have logDiscr_6 : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact hexpImpl iA tA hIABound
  have colIdentityMemValuationSubring := iocBound_3 (f := fun μ => (finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ)
    (de := depth F finiteTypeEqSpec.rangeIndicator j₀ vr) (n := (finiteTypeEqSpec.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) rEqZero hfnImpl hfm hValueEqZero_42 hf1 (monotoneOnDepth hD) hMulNonneg_5 hβ hHBound_2
    (by positivity) logDiscr_6 hP2 algebraMapInProof_158 hValuePos_4 hs
  beta_reduce at colIdentityMemValuationSubring
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ + (g.leRfl iA tA).stepSub_3 μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (finiteTypeEqSpec.cardBoundLeRfl iA).rangeIndicator_5 μ * min ((finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (finiteTypeEqSpec.cardBoundLeRfl iA).rangeIndicator_5 μ * min ((finiteTypeEqSpec.cardBoundLeRfl iA).stepSub_3 μ * μ) s / μ)]
    · apply setIntegral_mono_set (DepTauCardDepData.integrableOnGtRangeIndicator _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact DepTauCardDepData.rangeIndicatorNonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [hT0Impl μ hμ.2, add_zero, DepTauCardDepData.rangeIndicatorEqMin _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.leRfl iA tA).rangeIndicator_5 μ * min ((g.leRfl iA tA).stepSub_3 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.leRfl iA tA).rangeIndicator_5 μ * min ((g.leRfl iA tA).stepSub_3 μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt algebraMapInProof_158 hμ.1
      apply setIntegral_mono_set (DepTauCardDepData.integrableOnGtRangeIndicator _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact DepTauCardDepData.rangeIndicatorNonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [DepTauCardDepData.rangeIndicatorEqMin _ (fun _ => rfl) hs0, (coefficientNormInProof μ hμ).1, one_mul]
  have submonoidInProof := (finiteTypeEqSpec.cardBoundLeRfl iA).ioiLeMvPolynomial (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.leRfl iA tA).ioiLeMvPolynomial (hi := r * a) (P := P) hs0 (by omega) realInProof_46.le
  linarith

end ZeroFreeHalfPlane
