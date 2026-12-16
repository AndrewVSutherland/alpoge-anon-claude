import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core.KmaxNormLeNormSubAddTheory
open Hyperbolic (Space detIdentity)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def matrixIdentity_3 (R : SpaceMvPolynomialIsCoveringMapOnData Y N) (ξ : Space N) (e : Y → ℂ) (w : Y) : ℝ :=
  (detIdentity (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + detIdentity (R.p w) + ‖1 - e w‖ ^ 2)

private lemma valueNonneg_9 (u : Space N) : 0 ≤ detIdentity u := Finset.sum_nonneg fun _ _ => by positivity

private lemma normLeDetIdentity_2 (u : Space N) : ‖u‖ ^ 2 ≤ detIdentity u := by
  have h : ‖u‖ ≤ Real.sqrt (detIdentity u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (valueNonneg_9 u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (valueNonneg_9 u)).1 h

private lemma detIdentityLeNorm_4 (u : Space N) : detIdentity u ≤ N * ‖u‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma detIdentityBound_28 (v ξ : Space N) : detIdentity v ≤ 2 * detIdentity (v - ξ) + 2 * detIdentity ξ := by
  unfold detIdentity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma continuousDetIdentity : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity; fun_prop

omit [TopologicalSpace Y] in
private lemma cardStrictBound_2 (R : SpaceMvPolynomialIsCoveringMapOnData Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + detIdentity (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := valueNonneg_9 (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma matrixIdentityNonneg (R : SpaceMvPolynomialIsCoveringMapOnData Y N) (ξ : Space N) (e : Y → ℂ) (w : Y) : 0 ≤ matrixIdentity_3 R ξ e w := by
  unfold matrixIdentity_3; have := valueNonneg_9 (R.p w - ξ); have := cardStrictBound_2 R e w; positivity

private lemma mLeAdd_9 {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma continuousOnMatrixIdentity (hS : FderivMvPolynomialCondition) {R : SpaceMvPolynomialIsCoveringMapOnData Y N} (hR : R.MvPolynomialEvalCondition) (ξ : Space N) {e : Y → ℂ}
    (he : R.OpensDifferentiableAtToMulData e) : ContinuousOn (matrixIdentity_3 R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, t2SpaceInProof_4, -, -⟩ := hS N Y R hR
  have qIdentity := t2SpaceInProof_4 e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub qIdentity).norm).pow 2
  refine ContinuousOn.div ((continuousDetIdentity.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (continuousDetIdentity.comp_continuousOn hp)).add h1) fun w _ => (cardStrictBound_2 R e w).ne'

private lemma matrixIdentityIdentity_33 (hS : FderivMvPolynomialCondition) {R : SpaceMvPolynomialIsCoveringMapOnData Y N} (hR : R.MvPolynomialEvalCondition) {ξ : Space N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.OpensDifferentiableAtToMulData e) (h01Impl : ∀ w ∈ R.detLogIff ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.detLogIff ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ matrixIdentity_3 R ξ e w ∨ ∃ w₀ ∈ R.detLogIff ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, hFderivIdentity_24, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : Space N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := hFderivIdentity_24 (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have hValuationIdentity_10 : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have logHeightLeFinrank : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.detLogIff ξ := (hbij ξ hValuationIdentity_10).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds hValuationIdentity_10)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds hValuationIdentity_10] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds hValuationIdentity_10)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, hMetricEventuallyNhdsIff_3⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 logHeightLeFinrank)
  set δ' := min (min δ ρ) 1 with hLe_2
  have hLtMinIdentity_3 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := detIdentity ξ
  have hs : 0 ≤ s := valueNonneg_9 ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ht0Impl : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ detIdentity (R.p w) := valueNonneg_9 _
  have ha0 : 0 ≤ detIdentity (R.p w - ξ) := valueNonneg_9 _
  have hP2 := detIdentityBound_28 (R.p w) ξ
  by_cases hfarImpl : δ' ≤ ‖R.p w - ξ‖
  · left
    refine mLeAdd_9 hc1 ht0Impl hP0 ?_
    have sumBound : d ≤ detIdentity (R.p w - ξ) :=
      (pow_le_pow_left₀ hLtMinIdentity_3.le hfarImpl 2).trans (normLeDetIdentity_2 _)
    have h1 : 1 ≤ detIdentity (R.p w - ξ) / d := (one_le_div hd).2 sumBound
    have hkeyImpl : m₁ * (1 + 2 * detIdentity (R.p w - ξ) + 2 * s) ≤ detIdentity (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : detIdentity (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (detIdentity (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + detIdentity (R.p w)) ≤ m₁ * (1 + 2 * detIdentity (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := hkeyImpl
  · rw [not_le] at hfarImpl
    have hInrIdentity_20 : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact hfarImpl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hwO : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact hfarImpl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.detLogIff (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ hwO).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.detLogIff ξ := (hbij ξ hValuationIdentity_10).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := hMetricEventuallyNhdsIff_3 (by rwa [mem_ball] at hInrIdentity_20) k
    rcases h01Impl _ hmem with h0 | h1
    · left
      have finsuppSingle_53 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have hgeImpl : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have valuationAlgebraMap_5 : ‖R.p w - ξ‖ ≤ 1 := hfarImpl.le.trans (min_le_right _ _)
      have haN : detIdentity (R.p w - ξ) ≤ N := by
        have := detIdentityLeNorm_4 (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hPowBound_76 : 1 + detIdentity (R.p w) ≤ M := by simp only [M]; linarith
      unfold matrixIdentity_3
      rw [le_div_iff₀ (cardStrictBound_2 R e w)]
      have hcmImpl : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have hAddEqFieldSimp_3 : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have hByIdentity_656 : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + detIdentity (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul hcmImpl (by linarith) (by positivity) hm₂.le
        _ ≤ detIdentity (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hByIdentity_656)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma normLeExp_40 (hS : FderivMvPolynomialCondition) {r : ℕ} {R : SpaceMvPolynomialIsCoveringMapOnData Y N} (hR : R.MvPolynomialEvalCondition)
    (ξ : Fin r → Space N) (e : Fin r → Y → ℂ) (he : ∀ j, R.OpensDifferentiableAtToMulData (e j))
    (hdisj : ∀ j k w, w ∈ R.detLogIff (ξ j) → e j w = 1 → w ∈ R.detLogIff (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.detLogIff (ξ j)) (h1 : e j w₀ = 1) (hvImpl : R.IsLocalRingMaximalIdealCondition f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, t2SpaceInProof_4, -, -⟩ := hS N Y R hR
  have hKmaxInProof : w₀ ∈ R.Ω := hw₀.1
  have hKmaxInProof_2 : R.p w₀ = ξ j := hw₀.2
  obtain ⟨submonoidEnd_2, hcoverAdm⟩ := hvImpl
  have hCastPosIdentity : ∀ k, k ≠ j → 0 < matrixIdentity_3 R (ξ k) (e k) w₀ := by
    intro k hk
    unfold matrixIdentity_3
    refine div_pos ?_ (cardStrictBound_2 R (e k) w₀)
    rcases (add_nonneg (valueNonneg_9 (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : detIdentity (R.p w₀ - ξ k) = 0 := by
        have := valueNonneg_9 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := valueNonneg_9 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := normLeDetIdentity_2 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have mvPolynomialOptionEquivPolynomial : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨hKmaxInProof, hpk⟩ mvPolynomialOptionEquivPolynomial).symm
  have hotherImpl : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → matrixIdentity_3 R (ξ k) (e k) w₀ / 2 < matrixIdentity_3 R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (continuousOnMatrixIdentity hS hR (ξ k) (he k)).continuousWithinAt hKmaxInProof
      filter_upwards [hc.eventually_const_lt (half_lt_self (hCastPosIdentity k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + detIdentity (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (continuousDetIdentity.comp_continuousOn hp)).add
      (((continuousOn_const.sub (t2SpaceInProof_4 _ (he j))).norm).pow 2)).continuousWithinAt hKmaxInProof
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = 1 + detIdentity (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := cardStrictBound_2 R (e j) w₀; rw [hMdefImpl]; linarith
  have hDetIdentityEqBy_6 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + detIdentity (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [hMdefImpl]; exact hden.eventually_lt_const (lt_add_one _)
  have primeCharP : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt hKmaxInProof).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (matrixIdentity_3 R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdefImpl]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (hCastPosIdentity k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [hBallIdentity_2]; exact Real.exp_pos _
  refine ⟨submonoidEnd_2 ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [hcoverAdm, hotherImpl, hDetIdentityEqBy_6, primeCharP] with w hfv hw hD primeFactorsInProof_7
  rw [hKmaxInProof_2] at hfv
  obtain ⟨q, rangePolynomial_2⟩ : ∃ q : ℝ, q = matrixIdentity_3 R (ξ j) (e j) w := ⟨_, rfl⟩
  have hq0Impl : 0 ≤ q := rangePolynomial_2 ▸ matrixIdentityNonneg R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ submonoidEnd_2 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (submonoidEnd_2 * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = submonoidEnd_2 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have coeffCondition_101 : q * (1 + detIdentity (R.p w) + ‖1 - e j w‖ ^ 2) = detIdentity (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [rangePolynomial_2, matrixIdentity_3]; field_simp [(cardStrictBound_2 R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ detIdentity (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := normLeDetIdentity_2 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + detIdentity (R.p w) + ‖1 - e j w‖ ^ 2) := coeffCondition_101.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le hq0Impl
      _ = M * q := mul_comm _ _
  have hprodImpl : q ^ μ * B ≤ ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), rangePolynomial_2, hBdefImpl]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rangePolynomial_2 ▸ hq0Impl) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (hCastPosIdentity k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (hCastPosIdentity k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have hexpImpl : E ≤ Real.exp (L w) := by rw [hBallIdentity_2]; exact Real.exp_le_exp.2 primeFactorsInProof_7.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ :=
    mul_le_mul hexpImpl hprodImpl (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ submonoidEnd_2 ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ submonoidEnd_2 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ submonoidEnd_2 ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = submonoidEnd_2 ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem normLeExp_26 (hS : FderivMvPolynomialCondition) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : SpaceMvPolynomialIsCoveringMapOnData Y N}
    (hR : R.MvPolynomialEvalCondition) (ξ : Fin r → Space N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.OpensDifferentiableAtToMulData (e j)) (h01Impl : ∀ j, ∀ w ∈ R.detLogIff (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.detLogIff (ξ j) → e j w = 1 → w ∈ R.detLogIff (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (hvImpl : ∀ j, ∀ w ∈ R.detLogIff (ξ j), e j w = 1 → R.IsLocalRingMaximalIdealCondition f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((detIdentity (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + detIdentity (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.detLogIff (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := normLeExp_40 hS hR ξ e he hdisj hL μ hw₀ h1 (hvImpl j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ matrixIdentity_3 R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.detLogIff (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    matrixIdentityIdentity_33 hS hR (hξ j) (he j) (h01Impl j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.detLogIff (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, hHindep_2⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ)
  have hProdEqProdNonneg : 0 ≤ Real.exp (L w) * ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (matrixIdentityNonneg _ _ _ _) μ)
  by_cases hallImpl : ∀ j, c j ≤ matrixIdentity_3 R (ξ j) (e j) w
  · have hprodImpl : cc ≤ ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (hallImpl j) μ
    have hexpImpl : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left hprodImpl (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left hexpImpl (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, matrixIdentity_3 R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hProdEqProdNonneg
  · rw [not_forall] at hallImpl
    obtain ⟨j, hj⟩ := hallImpl
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, matrixIdentity_3 R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((hHindep_2 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) hProdEqProdNonneg
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hProdEqProdNonneg

end Arithmetic.MilnorWood.Core.KmaxNormLeNormSubAddTheory
