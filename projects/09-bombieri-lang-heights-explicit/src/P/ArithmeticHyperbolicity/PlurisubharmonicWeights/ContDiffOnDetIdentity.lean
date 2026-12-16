import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContinuousOnGtDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open StepProofs.ArithmeticHyperbolicCondition_21.OfRealCLMApplyContinuousOnFderivOfTheory

private def smoothTransitionInProof_2 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

private def smoothTransitionLog (a t : ℝ) : ℝ := 2 * smoothTransitionInProof_2 (Real.log (a + 2 - t)⁻¹)

private def smoothTransitionInProof (a K t : ℝ) : ℝ := K * smoothTransitionInProof_2 ((a + 2 - t)⁻¹ - 1 / 2)

private lemma hasDerivAtSmoothTransition_3 (x : ℝ) : HasDerivAt smoothTransitionInProof_2 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma contDiffSmoothTransition : ContDiff ℝ ∞ smoothTransitionInProof_2 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAtSmoothTransition_3 x).differentiableAt, ?_⟩
  have h : deriv smoothTransitionInProof_2 = Real.smoothTransition := funext fun x => (hasDerivAtSmoothTransition_3 x).deriv
  rw [h]
  exact Real.smoothTransition.contDiff

private lemma smoothTransitionEqZero_2 {x : ℝ} (hx : x ≤ 0) : smoothTransitionInProof_2 x = 0 := by
  unfold smoothTransitionInProof_2
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

private lemma smoothTransitionNonneg (x : ℝ) : 0 ≤ smoothTransitionInProof_2 x := by
  rcases le_total x 0 with hx | hx
  · rw [smoothTransitionEqZero_2 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

private lemma smoothTransitionLeX {x : ℝ} (hx : 0 ≤ x) : smoothTransitionInProof_2 x ≤ x := by
  have h := intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (fun s _ => Real.smoothTransition.le_one s)
  unfold smoothTransitionInProof_2
  simpa using h

private lemma smoothTransitionBound {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    Real.smoothTransition c * (x - c) ≤ smoothTransitionInProof_2 x := by
  unfold smoothTransitionInProof_2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..c, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg hc fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := Real.smoothTransition c) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable c x)
    (fun s hs => Real.smoothTransition.monotone hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [mul_comm]
  linarith

private lemma subLeSmoothTransition (x : ℝ) : x - 1 ≤ smoothTransitionInProof_2 x := by
  rcases le_total x 1 with hx | hx
  · linarith [smoothTransitionNonneg x]
  · have h := smoothTransitionBound zero_le_one hx
    rwa [Real.smoothTransition.one, one_mul] at h

private lemma hasDerivAtGtPow_6 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => (a + 2 - s)⁻¹) (((a + 2 - t)⁻¹) ^ 2) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id' t).const_sub (a + 2)).inv hd
  convert h using 1
  rw [inv_pow, neg_neg, one_div]

private lemma hasDerivAtGtLog {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (fun s => Real.log (a + 2 - s)⁻¹) (a + 2 - t)⁻¹ t := by
  have hd : 0 < a + 2 - t := by linarith
  have h := (hasDerivAtGtPow_6 ht).log (inv_pos.mpr hd).ne'
  convert h using 1
  field_simp

private lemma hasDerivAtSmoothTransition_2 {a t : ℝ} (ht : t < a + 2) :
    HasDerivAt (smoothTransitionLog a)
      (2 * (Real.smoothTransition (Real.log (a + 2 - t)⁻¹) * (a + 2 - t)⁻¹)) t :=
  ((hasDerivAtSmoothTransition_3 _).comp t (hasDerivAtGtLog ht)).const_mul 2

private lemma hasDerivAtSmoothTransition {a K t : ℝ} (ht : t < a + 2) :
    HasDerivAt (smoothTransitionInProof a K)
      (K * (Real.smoothTransition ((a + 2 - t)⁻¹ - 1 / 2) * ((a + 2 - t)⁻¹) ^ 2)) t :=
  ((hasDerivAtSmoothTransition_3 _).comp t ((hasDerivAtGtPow_6 ht).sub_const (1 / 2))).const_mul K

private lemma contDiffAtInProof_14 {a t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (smoothTransitionLog a) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  have hu : (a + 2 - t)⁻¹ ≠ 0 := inv_ne_zero hd
  exact contDiffAt_const.mul (contDiffSmoothTransition.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).log hu))

private lemma contDiffAtSmoothTransition {a K t : ℝ} (ht : t < a + 2) : ContDiffAt ℝ ∞ (smoothTransitionInProof a K) t := by
  have hd : a + 2 - t ≠ 0 := by linarith
  exact contDiffAt_const.mul (contDiffSmoothTransition.contDiffAt.comp t
    (((contDiffAt_const.sub contDiffAt_id).inv hd).sub contDiffAt_const))

private lemma valueEqZero_1267 {a t : ℝ} (ht : t ≤ a + 1) : smoothTransitionLog a t = 0 := by
  unfold smoothTransitionLog
  rw [smoothTransitionEqZero_2, mul_zero]
  rw [Real.log_inv, neg_nonpos]
  exact Real.log_nonneg (by linarith)

private lemma smoothTransitionEqZero {a K t : ℝ} (ht : t ≤ a) : smoothTransitionInProof a K t = 0 := by
  unfold smoothTransitionInProof
  rw [smoothTransitionEqZero_2, mul_zero]
  have h : (a + 2 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

private lemma valueNonneg_357 (a t : ℝ) : 0 ≤ smoothTransitionLog a t :=
  mul_nonneg zero_le_two (smoothTransitionNonneg _)

private lemma powLeExp_29 {a t : ℝ} (ht : t < a + 2) :
    ((a + 2 - t)⁻¹) ^ 2 ≤ Real.exp 2 * Real.exp (smoothTransitionLog a t) := by
  have hu : 0 < (a + 2 - t)⁻¹ := inv_pos.mpr (by linarith)
  have hk : smoothTransitionLog a t = 2 * smoothTransitionInProof_2 (Real.log (a + 2 - t)⁻¹) := rfl
  have hl := subLeSmoothTransition (Real.log (a + 2 - t)⁻¹)
  calc ((a + 2 - t)⁻¹) ^ 2
      = Real.exp (Real.log (a + 2 - t)⁻¹) * Real.exp (Real.log (a + 2 - t)⁻¹) := by
        rw [Real.exp_log hu]; ring
    _ = Real.exp (Real.log (a + 2 - t)⁻¹ + Real.log (a + 2 - t)⁻¹) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 + smoothTransitionLog a t) := Real.exp_le_exp.mpr (by rw [hk]; linarith)
    _ = Real.exp 2 * Real.exp (smoothTransitionLog a t) := Real.exp_add _ _

private lemma smoothTransitionDeriv {a M t : ℝ} (hM : 0 ≤ M) (ht : t < a + 2) :
    let K := (8 * M + 4) / Real.smoothTransition (1 / 2)
    2 * smoothTransitionLog a t ≤ smoothTransitionInProof a K t ∧
    2 * deriv (smoothTransitionLog a) t ^ 2 * M ≤ deriv (smoothTransitionInProof a K) t ∧
    0 ≤ deriv (smoothTransitionInProof a K) t ∧ 0 ≤ deriv (deriv (smoothTransitionInProof a K)) t := by
  intro K
  have hc₀ : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc₀.le
  have hKc : K * Real.smoothTransition (1 / 2) = 8 * M + 4 := div_mul_cancel₀ _ hc₀.ne'
  set u := (a + 2 - t)⁻¹ with starProjectionInProof
  have hu : 0 < u := inv_pos.mpr (by linarith)
  set L := Real.log u with logInProof_181
  have hLeMinIdentity := Real.smoothTransition.nonneg (u - 1 / 2)
  have hSmoothTransitionIdentity_2 := Real.smoothTransition.nonneg L
  have hSmoothTransitionIdentity_3 := Real.smoothTransition.le_one L
  have hχ' : deriv (smoothTransitionInProof a K) t = K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
    (hasDerivAtSmoothTransition ht).deriv
  have hκ' : deriv (smoothTransitionLog a) t = 2 * (Real.smoothTransition L * u) :=
    (hasDerivAtSmoothTransition_2 ht).deriv
  have hDerivEqBy : 0 ≤ deriv (smoothTransitionInProof a K) t := by
    rw [hχ']; exact mul_nonneg hK (mul_nonneg hLeMinIdentity (sq_nonneg _))
  have logHeightLeFinrank : deriv (smoothTransitionInProof a K) =ᶠ[𝓝 t]
      fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (hasDerivAtSmoothTransition hs).deriv
  have hstdImpl : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - 1 / 2)) (u - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hD := ((hstdImpl.comp t ((hasDerivAtGtPow_6 ht).sub_const (1 / 2))).mul
    ((hasDerivAtGtPow_6 ht).pow 2)).const_mul K
  have hmono := Real.smoothTransition.monotone.deriv_nonneg (x := u - 1 / 2)
  refine ⟨?_, ?_, hDerivEqBy, ?_⟩
  · by_cases hAbsPosIdentity : L ≤ 0
    · rw [show smoothTransitionLog a t = 0 from by
        show 2 * smoothTransitionInProof_2 L = 0
        rw [smoothTransitionEqZero_2 hAbsPosIdentity, mul_zero]]
      rw [mul_zero]
      exact mul_nonneg hK (smoothTransitionNonneg _)
    · have hAbsPosIdentity := not_le.mp hAbsPosIdentity
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr hAbsPosIdentity)
      have h1 : smoothTransitionInProof_2 L ≤ L := smoothTransitionLeX hAbsPosIdentity.le
      have h2 : L ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      have h3 := smoothTransitionBound (c := 1 / 2) (x := u - 1 / 2) (by norm_num) (by linarith)
      have h4 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) ≤ K * smoothTransitionInProof_2 (u - 1 / 2) :=
        mul_le_mul_of_nonneg_left h3 hK
      have h5 : K * (Real.smoothTransition (1 / 2) * (u - 1 / 2 - 1 / 2)) = (8 * M + 4) * (u - 1) := by
        rw [← mul_assoc, hKc]; ring
      show 2 * (2 * smoothTransitionInProof_2 L) ≤ K * smoothTransitionInProof_2 (u - 1 / 2)
      nlinarith
  · rw [hκ', hχ']
    by_cases hAbsPosIdentity : L ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hAbsPosIdentity]
      simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hK (mul_nonneg hLeMinIdentity (sq_nonneg _))
    · have hAbsPosIdentity := not_le.mp hAbsPosIdentity
      have hu1 : 1 ≤ u := by
        by_contra h
        exact absurd (Real.log_nonpos hu.le (not_le.mp h).le) (not_le.mpr hAbsPosIdentity)
      have hMulMemAdjoin : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u - 1 / 2) :=
        Real.smoothTransition.monotone (by linarith)
      have hsq : Real.smoothTransition L ^ 2 ≤ 1 := pow_le_one₀ hSmoothTransitionIdentity_2 hSmoothTransitionIdentity_3
      have h1 : K * (Real.smoothTransition (1 / 2) * u ^ 2) ≤ K * (Real.smoothTransition (u - 1 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMulMemAdjoin (sq_nonneg _)) hK
      have h2 : K * (Real.smoothTransition (1 / 2) * u ^ 2) = (8 * M + 4) * u ^ 2 := by
        rw [← mul_assoc, hKc]
      have h3 : Real.smoothTransition L ^ 2 * (u ^ 2 * M) ≤ u ^ 2 * M :=
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hM) hsq
      have h4 : 2 * (2 * (Real.smoothTransition L * u)) ^ 2 * M =
          8 * (Real.smoothTransition L ^ 2 * (u ^ 2 * M)) := by ring
      rw [h4]
      nlinarith [sq_nonneg u]
  · have hD' : HasDerivAt
        (fun s => K * (Real.smoothTransition ((a + 2 - s)⁻¹ - 1 / 2) * ((a + 2 - s)⁻¹) ^ 2)) _ t := hD
    rw [logHeightLeFinrank.deriv_eq, hD'.deriv]
    refine mul_nonneg hK (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hmono (sq_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _)) (sq_nonneg _))

variable {n : ℕ}

private lemma derivLeB : ∃ B, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_)
  intro x hx
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]
    simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]
    simp

private lemma iccEqOne_4 {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {ρ : Space n → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a : ℝ} (hS : IsCompact {y ∈ Ω | ρ y ≤ a + 2}) :
    ∃ (η : ℕ → Space n → ℝ) (b : ℝ), (∀ k, ContDiffHasCompactSupportCondition {y ∈ Ω | ρ y < a + 2} fun z => (η k z : ℂ)) ∧
      (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ {y ∈ Ω | ρ y < a + 2},
        (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (smoothTransitionLog a (ρ y))) ∧
          ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1 := by
  obtain ⟨B, hB⟩ := derivLeB
  have continuousInProof_99 : ContinuousOn ρ Ω := hρ.continuousOn
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn
    ((hρ.continuousOn_fderiv_of_isOpen mvPowerSeriesPderiv (by simp)).mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1)
  set U := {y ∈ Ω | ρ y < a + 2} with hUdef
  have hU : IsOpen U := continuousInProof_99.isOpen_inter_preimage mvPowerSeriesPderiv isOpen_Iio
  have hpos : ∀ y ∈ U, 0 < a + 2 - ρ y := fun y hy => by linarith [hy.2]
  have hContDiffAtIdentity_19 : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => (hρ y hy.1).contDiffAt (mvPowerSeriesPderiv.mem_nhds hy.1)
  have differentiableOnEqExp : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun z => -Real.log (a + 2 - ρ z)) y := fun y hy =>
    ((contDiffAt_const.sub (hContDiffAtIdentity_19 y hy)).log (hpos y hy).ne').neg
  obtain ⟨f, hfeq⟩ : ∃ f : ℕ → Space n → ℝ,
      ∀ k, f k = fun z => 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) := ⟨_, fun _ => rfl⟩
  have hf : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (f k) y := fun k y hy => by
    rw [hfeq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp y ((differentiableOnEqExp y hy).sub contDiffAt_const))
  obtain ⟨CutOutInWeightContainsSpecial, hKc⟩ : ∃ CutOutInWeightContainsSpecial : ℕ → Set (Space n),
      ∀ k, CutOutInWeightContainsSpecial k = {y ∈ Ω | ρ y ≤ a + 2} ∩ ρ ⁻¹' Iic (a + 2 - Real.exp (-((k : ℝ) + 1))) := ⟨_, fun _ => rfl⟩
  have hIsClosedIdentity_4 : ∀ k, IsClosed (CutOutInWeightContainsSpecial k) := fun k => by
    rw [hKc]
    exact (continuousInProof_99.mono fun y (hy : y ∈ {y ∈ Ω | ρ y ≤ a + 2}) => hy.1).preimage_isClosed_of_isClosed
      hS.isClosed isClosed_Iic
  have hIsCompactIdentity_4 : ∀ k, IsCompact (CutOutInWeightContainsSpecial k) := fun k =>
    hS.of_isClosed_subset (hIsClosedIdentity_4 k) (by rw [hKc]; exact inter_subset_left)
  have hKU : ∀ k, CutOutInWeightContainsSpecial k ⊆ U := fun k y hy => by
    rw [hKc] at hy
    have h1 := Real.exp_pos (-((k : ℝ) + 1))
    have h2 : ρ y ≤ a + 2 - Real.exp (-((k : ℝ) + 1)) := hy.2
    exact ⟨hy.1.1, by linarith⟩
  obtain ⟨η, hAevalIdentity_40⟩ : ∃ η : ℕ → Space n → ℝ, ∀ k, η k = U.indicator (f k) := ⟨_, fun _ => rfl⟩
  have hzeroImpl : ∀ k z, z ∉ CutOutInWeightContainsSpecial k → η k z = 0 := by
    intro k z hz
    rw [hAevalIdentity_40]
    by_cases hzUImpl : z ∈ U
    · rw [Set.indicator_of_mem hzUImpl, hfeq]
      have hlt : a + 2 - Real.exp (-((k : ℝ) + 1)) < ρ z := by
        by_contra h
        rw [hKc] at hz
        exact hz ⟨⟨hzUImpl.1, hzUImpl.2.le⟩, not_lt.1 h⟩
      have h1 : a + 2 - ρ z < Real.exp (-((k : ℝ) + 1)) := by linarith
      have h2 : Real.log (a + 2 - ρ z) < -((k : ℝ) + 1) := (Real.log_lt_iff_lt_exp (hpos z hzUImpl)).2 h1
      show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 0
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · simp [hzUImpl]
  have hSmoothTransition : ∀ k, ∀ y ∈ U, η k =ᶠ[𝓝 y] f k := fun k y hy => by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [hAevalIdentity_40]
    exact Set.indicator_of_mem hz _
  have hContDiffEqBy_2 : ∀ k, ContDiff ℝ ∞ (η k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf k z hz).congr_of_eventuallyEq (hSmoothTransition k z hz)
    · have hAdjoinMembership_2 : z ∉ CutOutInWeightContainsSpecial k := fun h => hz (hKU k h)
      have : η k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(hIsClosedIdentity_4 k).isOpen_compl.mem_nhds hAdjoinMembership_2] with w hw
        exact hzeroImpl k w hw
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨η, B ^ 2 * B₁ ^ 2 * Real.exp 2, fun k => ⟨?_, ?_, ?_⟩, fun k z => ?_, fun y hy => ⟨fun k => ?_, ?_⟩⟩
  · simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp (hContDiffEqBy_2 k)
  · exact HasCompactSupport.intro (hIsCompactIdentity_4 k) fun z hz => by simp [hzeroImpl k z hz]
  · refine (closure_minimal ?_ (hIsClosedIdentity_4 k)).trans (hKU k)
    intro z hz
    by_contra hAdjoinMembership_2
    exact hz (by simp [hzeroImpl k z hAdjoinMembership_2])
  · rw [hAevalIdentity_40]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, hfeq]
      exact ⟨by linarith [Real.smoothTransition.le_one (-Real.log (a + 2 - ρ z) - k)],
        by linarith [Real.smoothTransition.nonneg (-Real.log (a + 2 - ρ z) - k)]⟩
    · simp [hz]
  · have hNatDegreeStrictBound_2 : HasFDerivAt ρ (fderiv ℝ ρ y) y := ((hContDiffAtIdentity_19 y hy).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt (fun z => -Real.log (a + 2 - ρ z)) (-((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y))) y :=
      (((hasFDerivAt_const (a + 2) y).sub hNatDegreeStrictBound_2).log (hpos y hy).ne').neg
    have hF : HasFDerivAt (f k) (-(deriv Real.smoothTransition (-Real.log (a + 2 - ρ y) - k) •
        -((a + 2 - ρ y)⁻¹ • (0 - fderiv ℝ ρ y)))) y := by
      rw [hfeq]
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt y
        (hL.sub_const (k : ℝ))).const_sub 1
    have hu : 0 < (a + 2 - ρ y)⁻¹ := inv_pos.2 (hpos y hy)
    have hnorm : ‖fderiv ℝ (η k) y‖ ≤ B * ((a + 2 - ρ y)⁻¹ * B₁) := by
      rw [(hSmoothTransition k y hy).fderiv_eq, hF.fderiv]
      simp only [norm_neg, norm_smul, zero_sub, Real.norm_eq_abs, abs_of_pos hu]
      have h1 := hB (-Real.log (a + 2 - ρ y) - k)
      have h2 : ‖fderiv ℝ ρ y‖ ≤ B₁ := hB₁ y ⟨hy.1, hy.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu.le) (mul_nonneg hu.le (norm_nonneg _)) hB0
    have hsq := powLeExp_29 (a := a) (t := ρ y) hy.2
    calc ‖fderiv ℝ (η k) y‖ ^ 2 ≤ (B * ((a + 2 - ρ y)⁻¹ * B₁)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B ^ 2 * B₁ ^ 2 * ((a + 2 - ρ y)⁻¹) ^ 2 := by ring
      _ ≤ B ^ 2 * B₁ ^ 2 * (Real.exp 2 * Real.exp (smoothTransitionLog a (ρ y))) := by gcongr
      _ = B ^ 2 * B₁ ^ 2 * Real.exp 2 * Real.exp (smoothTransitionLog a (ρ y)) := by ring
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-Real.log (a + 2 - ρ y))
    refine ⟨k₀, ?_⟩
    filter_upwards [hU.mem_nhds hy, (differentiableOnEqExp y hy).continuousAt.eventually_lt continuousAt_const hk₀]
      with z hz hzkImpl k hk
    have hzk' : -Real.log (a + 2 - ρ z) < k₀ := hzkImpl
    have hkkImpl : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [hAevalIdentity_40, Set.indicator_of_mem hz, hfeq]
    show 1 - Real.smoothTransition (-Real.log (a + 2 - ρ z) - k) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

private lemma topStrictBound_6 {U S : Set (Space n)} (hU : IsOpen U) (hUS : U ⊆ S) (hS : IsCompact S)
    {f w : Space n → ℝ} {C : ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ C) : eNNRealLeMetric U f w < ⊤ := by
  unfold eNNRealLeMetric
  calc ∫⁻ y in U, ENNReal.ofReal (f y * Real.exp (-w y))
      ≤ ∫⁻ _ in U, ENNReal.ofReal C :=
        setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (h y hy)
    _ = ENNReal.ofReal C * volume U := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hUS).trans_lt hS.measure_lt_top)

private lemma setLIntegralMonoENNRealLe {U V : Set (Space n)} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {f f' w w' : Space n → ℝ} (h : ∀ y ∈ U, f y * Real.exp (-w y) ≤ f' y * Real.exp (-w' y)) :
    eNNRealLeMetric U f w ≤ eNNRealLeMetric V f' w' :=
  (setLIntegral_mono' hU fun y hy => ENNReal.ofReal_le_ofReal (h y hy)).trans (lintegral_mono_set hUV)

theorem contDiffOnDetIdentity : ArithmeticHyperbolicCondition_21 := by
  intro hL hT n Ω Q g F φ₀ mvPowerSeriesPderiv hQ smoothTransitionInProof_3 hD
  obtain ⟨isOpenInProof_37, ρ₀, hOneBound_25, hSmoothTransition_5, hSmoothTransition_6⟩ := mvPowerSeriesPderiv
  obtain ⟨hg, hφ₀, hF, symplecticGroupInProof_20⟩ := hD
  have hρ : ContDiffOn ℝ ∞ (fun z => ρ₀ z + detIdentity z) Ω := hOneBound_25.add contDiffGt.contDiffOn
  have continuousInProof_99 : ContinuousOn (fun z => ρ₀ z + detIdentity z) Ω := hρ.continuousOn
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ Q, ρ₀ y + detIdentity y ≤ a := by
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (continuousInProof_99.mono smoothTransitionInProof_3)
    exact ⟨C, fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy)⟩
  have hS : IsCompact {y ∈ Ω | ρ₀ y + detIdentity y ≤ a + 2} := by
    have hK := hSmoothTransition_6 (a + 2)
    have hSeq : {y ∈ Ω | ρ₀ y + detIdentity y ≤ a + 2} =
        {y ∈ Ω | ρ₀ y ≤ a + 2} ∩ (fun z => ρ₀ z + detIdentity z) ⁻¹' Iic (a + 2) := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [valueNonneg_9 y]⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hSeq]
    exact hK.of_isClosed_subset ((continuousInProof_99.mono fun y hy => hy.1).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Iic) inter_subset_left
  set Ω' : Set (Space n) := {y ∈ Ω | ρ₀ y + detIdentity y < a + 2} with spaceDetIdentity_2
  have hIsOpenEqContinuousOn : IsOpen Ω' := continuousInProof_99.isOpen_inter_preimage isOpenInProof_37 isOpen_Iio
  have hSmoothTransition_4 : Ω' ⊆ Ω := fun y hy => hy.1
  have hDetIdentityIdentity_7 : Ω' ⊆ {y ∈ Ω | ρ₀ y + detIdentity y ≤ a + 2} := fun y hy => ⟨hy.1, hy.2.le⟩
  have hSmoothTransition_2 : Q ⊆ Ω' := fun y hy => ⟨smoothTransitionInProof_3 hy, by linarith [ha y hy]⟩
  obtain ⟨M₀, hOneBound_23⟩ := hS.exists_bound_of_continuousOn
    ((continuousOnGtDetIdentity isOpenInProof_37 (ofRealCLM.contDiff.comp_contDiffOn hρ)).1.mono fun y hy => hy.1)
  set M := max M₀ 0 with hMdefImpl
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ y ∈ Ω', detIdentity (fun j => endInProof_2 (fun z => ((ρ₀ z + detIdentity z : ℝ) : ℂ)) y (tendstoGtAtTop_3 j)) ≤ M := by
    intro y hy
    have := hOneBound_23 y (hDetIdentityIdentity_7 hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set K := (8 * M + 4) / Real.smoothTransition (1 / 2) with hLogIdentity_4
  have hwc : ∀ y ∈ Ω', 2 * smoothTransitionLog a (ρ₀ y + detIdentity y) ≤ smoothTransitionInProof a K (ρ₀ y + detIdentity y) ∧
      2 * deriv (smoothTransitionLog a) (ρ₀ y + detIdentity y) ^ 2 * M ≤ deriv (smoothTransitionInProof a K) (ρ₀ y + detIdentity y) ∧
      0 ≤ deriv (smoothTransitionInProof a K) (ρ₀ y + detIdentity y) ∧
      0 ≤ deriv (deriv (smoothTransitionInProof a K)) (ρ₀ y + detIdentity y) := fun y hy => smoothTransitionDeriv hM hy.2
  have aevalInProof_88 : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ρ₀ z + detIdentity z) y := fun y hy =>
    (hρ y hy).contDiffAt (isOpenInProof_37.mem_nhds hy)
  have hψ : ContDiffOn ℝ ∞ (fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := smoothTransitionLog a) y (contDiffAtInProof_14 (a := a) hy.2) (aevalInProof_88 y hy.1)).contDiffWithinAt
  have hχ : ContDiffOn ℝ ∞ (fun z => smoothTransitionInProof a K (ρ₀ z + detIdentity z)) Ω' := fun y hy =>
    (ContDiffAt.comp (g := smoothTransitionInProof a K) y (contDiffAtSmoothTransition (a := a) hy.2) (aevalInProof_88 y hy.1)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ (fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) Ω' :=
    (hφ₀.mono hSmoothTransition_4).add hχ
  have hSmoothTransition_3 : ContDiffOnContinuousOnCondition Ω' g F φ₀ :=
    ⟨hg.mono hSmoothTransition_4, hφ₀.mono hSmoothTransition_4, hF.mono hSmoothTransition_4, fun y hy => symplecticGroupInProof_20 y (hSmoothTransition_4 hy)⟩
  have hBallMembership_4 : ∀ y ∈ Ω', ∀ v, fderivInProof φ₀ y v + 2 * detIdentity (fun j => endInProof_2 (fun z =>
      ((smoothTransitionLog a (ρ₀ z + detIdentity z) : ℝ) : ℂ)) y (tendstoGtAtTop_3 j)) * detIdentity v ≤
        fderivInProof (fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) y v := by
    intro y hy v
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
    have hContDiffAtIdentity_15 : ContDiffAt ℝ ∞ ρ₀ y := (hOneBound_25 y hy.1).contDiffAt (isOpenInProof_37.mem_nhds hy.1)
    have hContDiffAtIdentity_11 : ContDiffAt ℝ ∞ φ₀ y := (hφ₀ y hy.1).contDiffAt (isOpenInProof_37.mem_nhds hy.1)
    have hEqInProof_49 : ContDiffAt ℝ ∞ (smoothTransitionInProof a K) (ρ₀ y + detIdentity y) := contDiffAtSmoothTransition (a := a) hy.2
    have e1 : fderivInProof (fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) y v =
        fderivInProof φ₀ y v + fderivInProof (smoothTransitionInProof a K ∘ fun z => ρ₀ z + detIdentity z) y v :=
      addIdentity_29 (g := smoothTransitionInProof a K ∘ fun z => ρ₀ z + detIdentity z) (hContDiffAtIdentity_11.of_le h2)
        ((ContDiffAt.comp (g := smoothTransitionInProof a K) y hEqInProof_49 (aevalInProof_88 y hy.1)).of_le h2) v
    have e2 := hL.2.2.1 (Space n) (smoothTransitionInProof a K) (fun z => ρ₀ z + detIdentity z) y v ((aevalInProof_88 y hy.1).of_le h2)
      (hEqInProof_49.of_le h2)
    have e3Impl : fderivInProof (fun z => ρ₀ z + detIdentity z) y v = fderivInProof ρ₀ y v + fderivInProof detIdentity y v :=
      addIdentity_29 (hContDiffAtIdentity_15.of_le h2) (contDiffGt.contDiffAt.of_le h2) v
    have e4 : fderivInProof detIdentity y v = detIdentity v := (hL.2.2.2 n y v).1
    have hFderivIdentity_22 : 0 ≤ fderivInProof ρ₀ y v := hSmoothTransition_5 y hy.1 v
    have hdψ : detIdentity (fun j => endInProof_2 (fun z => ((smoothTransitionLog a (ρ₀ z + detIdentity z) : ℝ) : ℂ)) y (tendstoGtAtTop_3 j)) =
        deriv (smoothTransitionLog a) (ρ₀ y + detIdentity y) ^ 2 *
          detIdentity (fun j => endInProof_2 (fun z => ((ρ₀ z + detIdentity z : ℝ) : ℂ)) y (tendstoGtAtTop_3 j)) := by
      rw [← detIdentityIdentity_11]
      congr 1
      funext j
      exact mulIdentity_692 ((aevalInProof_88 y hy.1).differentiableAt (by simp))
        ((contDiffAtInProof_14 hy.2).differentiableAt (by simp)).hasDerivAt (tendstoGtAtTop_3 j)
    obtain ⟨-, hw2Impl, hPowIdentity_11, hOneBound_37⟩ := hwc y hy
    have hMulVecEqZero := hMb y hy
    have hvImpl := valueNonneg_9 v
    have hd := valueNonneg_9 (fun j => endInProof_2 (fun z => ((ρ₀ z + detIdentity z : ℝ) : ℂ)) y (tendstoGtAtTop_3 j))
    rw [e1, e2, e3Impl, e4, hdψ]
    set κ' := deriv (smoothTransitionLog a) (ρ₀ y + detIdentity y)
    set χ' := deriv (smoothTransitionInProof a K) (ρ₀ y + detIdentity y)
    have h5 : 2 * (κ' ^ 2 * detIdentity (fun j => endInProof_2 (fun z => ((ρ₀ z + detIdentity z : ℝ) : ℂ)) y (tendstoGtAtTop_3 j))) ≤ χ' := by
      nlinarith [sq_nonneg κ']
    have h6Impl := mul_le_mul_of_nonneg_right h5 hvImpl
    have h7 : 0 ≤ deriv (deriv (smoothTransitionInProof a K)) (ρ₀ y + detIdentity y) *
        ‖endInProof_2 (fun z => ((ρ₀ z + detIdentity z : ℝ) : ℂ)) y v‖ ^ 2 := mul_nonneg hOneBound_37 (by positivity)
    nlinarith [mul_nonneg hPowIdentity_11 hFderivIdentity_22]
  obtain ⟨η, b, hOneBound_22, hLe_52, hProtected⟩ := iccEqOne_4 isOpenInProof_37 hρ hS
  have finrankInProof_23 : ∀ y, ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) -
      2 • fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) y =
        φ₀ y + (smoothTransitionInProof a K (ρ₀ y + detIdentity y) - 2 * smoothTransitionLog a (ρ₀ y + detIdentity y)) := by
    intro y
    simp only [Pi.sub_apply, two_smul, Pi.add_apply]
    ring
  have hSmoothTransitionGt : ∀ y, ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) -
      fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) y =
        φ₀ y + (smoothTransitionInProof a K (ρ₀ y + detIdentity y) - smoothTransitionLog a (ρ₀ y + detIdentity y)) := by
    intro y
    simp only [Pi.sub_apply]
    ring
  have hMatrixBound : ∀ y ∈ Ω', 0 ≤ smoothTransitionInProof a K (ρ₀ y + detIdentity y) - 2 * smoothTransitionLog a (ρ₀ y + detIdentity y) ∧
      0 ≤ smoothTransitionInProof a K (ρ₀ y + detIdentity y) - smoothTransitionLog a (ρ₀ y + detIdentity y) := by
    intro y hy
    have h1 := (hwc y hy).1
    have h2 := valueNonneg_357 a (ρ₀ y + detIdentity y)
    constructor <;> linarith
  have hgcImpl : ContinuousOn (fun y => ‖g y‖ ^ 2 * Real.exp (-φ₀ y)) Ω :=
    (hg.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (hgcImpl.mono fun y hy => hy.1)
  have hdc : ContinuousOn (fun y => (detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) * Real.exp (-φ₀ y)) Ω :=
    (continuousOnGtDetIdentity isOpenInProof_37 hg).2.mul (Real.continuous_exp.comp_continuousOn hφ₀.continuousOn.neg)
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn (hdc.mono fun y hy => hy.1)
  have hm1 : eNNRealLeMetric Ω' (fun y => ‖g y‖ ^ 2) ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) -
      2 • fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) < ⊤ := by
    refine topStrictBound_6 (C := C₁) hIsOpenEqContinuousOn hDetIdentityIdentity_7 hS fun y hy => ?_
    rw [finrankInProof_23]
    calc ‖g y‖ ^ 2 * Real.exp (-(φ₀ y + (smoothTransitionInProof a K (ρ₀ y + detIdentity y) - 2 * smoothTransitionLog a (ρ₀ y + detIdentity y))))
        ≤ ‖g y‖ ^ 2 * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hMatrixBound y hy).1])) (by positivity)
      _ ≤ C₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₁ y (hDetIdentityIdentity_7 hy))
  have hm2Impl : eNNRealLeMetric Ω' (fun y => detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j))
      ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) - fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) < ⊤ := by
    refine topStrictBound_6 (C := C₂) hIsOpenEqContinuousOn hDetIdentityIdentity_7 hS fun y hy => ?_
    rw [hSmoothTransitionGt]
    calc (detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) *
          Real.exp (-(φ₀ y + (smoothTransitionInProof a K (ρ₀ y + detIdentity y) - smoothTransitionLog a (ρ₀ y + detIdentity y))))
        ≤ (detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) * Real.exp (-φ₀ y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hMatrixBound y hy).2])) (valueNonneg_9 _)
      _ ≤ C₂ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₂ y (hDetIdentityIdentity_7 hy))
  obtain ⟨h, hh, hENNRealGt⟩ := hT n Ω' g F φ₀ (fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z))
    (fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) hIsOpenEqContinuousOn hSmoothTransition_3 hφ hψ hBallMembership_4 ⟨η, b, hOneBound_22, hLe_52, hProtected⟩ hm1 hm2Impl
  refine ⟨h, hh.mono (interior_subset.trans hSmoothTransition_2), ?_⟩
  have hAevalEqZero_2 : ∀ y ∈ Q, smoothTransitionInProof a K (ρ₀ y + detIdentity y) - 2 * smoothTransitionLog a (ρ₀ y + detIdentity y) = 0 := by
    intro y hy
    rw [smoothTransitionEqZero (ha y hy), valueEqZero_1267 (by linarith [ha y hy])]
    ring
  calc eNNRealLeMetric (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ₀
      ≤ eNNRealLeMetric Ω' (fun y => ‖g y - h y‖ ^ 2) ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) -
          2 • fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) := by
        refine setLIntegralMonoENNRealLe isOpen_interior.measurableSet (interior_subset.trans hSmoothTransition_2) fun y hy => ?_
        rw [finrankInProof_23, hAevalEqZero_2 y (interior_subset hy), add_zero]
    _ ≤ 2 * eNNRealLeMetric Ω' F ((fun z => φ₀ z + smoothTransitionInProof a K (ρ₀ z + detIdentity z)) -
          2 • fun z => smoothTransitionLog a (ρ₀ z + detIdentity z)) := hENNRealGt
    _ ≤ 2 * eNNRealLeMetric Ω F φ₀ := by
        gcongr
        refine setLIntegralMonoENNRealLe hIsOpenEqContinuousOn.measurableSet hSmoothTransition_4 fun y hy => ?_
        rw [finrankInProof_23]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hMatrixBound y hy).1]))
          (symplecticGroupInProof_20 y (hSmoothTransition_4 hy)).1

end Arithmetic.Hyperbolic
