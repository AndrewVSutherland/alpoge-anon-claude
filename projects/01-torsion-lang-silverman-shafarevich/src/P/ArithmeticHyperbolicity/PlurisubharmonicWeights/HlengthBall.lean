import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivNonneg
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SpaceNeZero
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.DifferentiableOnLeBall
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffLeNorm
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallLeENNReal

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma mulIdentity_61 (hL : SpaceContDiffAtCondition) {f : Space n → ℝ} {z : Space n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : Space n) : fderivInProof (fun x => m * f x) z u = m * fderivInProof f z u := by
  have h := hL.2.2.1 (Space n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma mulGt_56 {Ω Ω' : Set (Space n)} {w : Space n → ℝ} {m : ℝ} (hw : ExpConditionClosedBallCondition Ω w)
    (mvPowerSeriesPderiv : Ω' ⊆ Ω) (hm : 0 ≤ m) : ExpConditionClosedBallCondition Ω' (fun z => m * w z) := by
  obtain ⟨⟨hUpperSemicontinuousOnIdentity, hlb⟩, spanUniv_33⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v hvImpl => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((hUpperSemicontinuousOnIdentity x (mvPowerSeriesPderiv hx)).mono mvPowerSeriesPderiv) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (mvPowerSeriesPderiv hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := spanUniv_33 y v (fun ζ hζ => mvPowerSeriesPderiv (hvImpl ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma integralLeMul_2 {N : ℕ} {f : Space n → ENNReal} {B : Set (Space n)}
    {p : Fin N → Space n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases hNeInProof : (B ∩ ball (p j) t).Nonempty
          · exact hloc j hNeInProof
          · rw [not_nonempty_iff_eq_empty.1 hNeInProof, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma tsupportLeENNReal (hH : SpaceIsOpenCondition) {χ : Space n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (Space n)} {y : Space n} {H : Space n → ℂ}
    {W V : Space n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (algebraMapInProof_163 : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (differentiableOnBall_4 : DifferentiableOn ℂ H (ball y (R * s)))
    (eNNRealOfReal_12 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (hBallMembership_9 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : Space n → ℂ, ContDiffHasCompactSupportCondition U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      eNNRealLeMetric U (fun z => detIdentity fun j => fderivInProof_2 g z (tendstoGtAtTop_3 j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ eNNRealLeMetric U (fun z => ‖g z‖ ^ 2) W := by
  have hValueNonneg_81 : 0 < R * s := by positivity
  have hAnalyticOnNhdEqIsOpenBall : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H differentiableOnBall_4).1
  obtain ⟨hgcImpl, hCastSuccEqZMod_2, hHsupp_3, hgeqImpl, hgd⟩ := SupportEqContDiffProdTheory.contDiffLeNorm hχ h1 hsupp hK hValueNonneg_81 hAnalyticOnNhdEqIsOpenBall
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨hgcImpl, hCastSuccEqZMod_2, hHsupp_3.trans hU⟩, hHsupp_3, ?_, ?_⟩
  · have hAevalGtElim : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have hptImpl : ∀ z, ENNReal.ofReal ((detIdentity fun j => fderivInProof_2 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (tendstoGtAtTop_3 j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with hLamEqZero
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [hLamEqZero.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have hPowEqPowPos_10 : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [hLamEqZero.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have expInProof_149 := hBallMembership_9 z hPowEqPowPos_10 (by rw [mul_assoc]; exact hLamEqZero.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (detIdentity fun j => fderivInProof_2 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (tendstoGtAtTop_3 j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [eNNRealLeMetric]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => hptImpl z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul hAevalGtElim]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [eNNRealLeMetric]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine eNNRealOfReal_12.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have hz1Impl : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le algebraMapInProof_163
        _ = δ * (R * s) := by ring
    have hLogLeR_2 : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [hgeqImpl z hz1Impl]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z hLogLeR_2))) (sq_nonneg _)

private lemma powStrictBound_143 {Cc Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (hkeyImpl : Cc * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    Cc * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : Cc * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (Cc * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hkeyImpl (by positivity)

private lemma expBound_14 (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hBallIdentity_2]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, hLamBound_7⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have matroidInProof_2 : 4 ≤ R := (le_max_left _ _).trans hLamBound_7
  have hR0Impl : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have algebraMapInProof_163 : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans hLamBound_7
    rw [div_le_iff₀ hδ] at h
    linarith
  have hnnInProof : 0 < R * σ := mul_pos hR0Impl hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), matroidInProof_2, algebraMapInProof_163,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with matrixInProof_982
    have hPowEqOneLePow_54 : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have hR2Impl : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have hCardLeG_2 : E ≤ τ * R ^ (2 * n) := by
      rw [hBallIdentity_2, matrixInProof_982, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have extInProof_19 : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hXN : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [hAEqAdd]
      have := mul_le_mul_of_nonneg_left extInProof_19 hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right hCardLeG_2 (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have inlInProof_57 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have h6Impl : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem hlengthBall : ArithmeticHyperbolicCondition_25 := by
  intro hL hH hP hValuationIdentity_2 hDS hlength errInProof_16 dependsOnInProof_18 hSchemeEqO hbal n y₀ r b c w hn hr hc hw hb hd
  have cexpInProof_23 : ExpConditionClosedBallCondition (ball y₀ r) w := DetUpdateRowSmulDetUpdateRowSumTheory.fderivNonneg_2 hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, hBall_18⟩ := hValuationIdentity_2 n
  have hBallIdentity_10 := hBall_18 (ball y₀ r) w ρ isOpen_ball cexpInProof_23 hρ
  obtain ⟨Λ₀, hG⟩ := errInProof_16 n y₀ r b w ρ hr cexpInProof_23 hb hρ
  generalize hGdef : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), arithmeticHyperbolic ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ₀} = G at hG
  have monicInProof_33 : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      arithmeticHyperbolic ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← hGdef] at ha
    exact ha
  obtain ⟨Λ, expInProof_162⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have realInProof_47 : 1 ≤ Λ := expInProof_162 ▸ le_max_right _ _
  have hRestrictScalarsEqBy : Λ₀ ≤ Λ := expInProof_162 ▸ le_max_left _ _
  have hValueNonneg_23 : 0 < Λ := by linarith
  obtain ⟨l, starInProof_9⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have hAlgebraMapNeZero : 0 < l := by rw [starInProof_9]; positivity
  have hfacts : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (arithmeticHyperbolic ρ s w) z ∧ w z ≤ arithmeticHyperbolic ρ s w z ∧
      ∀ u, l * detIdentity u ≤ fderivInProof (arithmeticHyperbolic ρ s w) z u ∧ fderivInProof (arithmeticHyperbolic ρ s w) z u ≤ Λ * detIdentity u := by
    intro s hs z hz htrImpl
    obtain ⟨hcd, hle, -⟩ := hBallIdentity_10.2 s hs z hz
    have hdetImpl := hDS n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := hlength n _ z c hc (hcd.of_le (by simp)) hdetImpl
    refine ⟨hcd, hle, fun u => ⟨starInProof_9 ▸ h2 Λ htrImpl u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right htrImpl (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := dependsOnInProof_18 n
  obtain ⟨σ, hRoots_5⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have algebraMapInProof_146 : 0 < σ := by rw [hRoots_5]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := hRoots_5 ▸ min_le_left _ _
  have hPowEqBy_21 : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := hRoots_5 ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := hSchemeEqO n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, hHsupp_2, hχ, -, h1, hsupp, hK⟩ := SupportEqContDiffProdTheory.contDiffGt_3 n
  obtain ⟨c', hc', hDB'⟩ := hbal n G hG
  intro Cc
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, matroidInProof_2, algebraMapInProof_163, inlInProof_57, hτ1, hLe_55, hCardLeG, hkeyImpl⟩ := expBound_14 hn
    (Y := Cc * (n * hHsupp_2 ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := Cc + 1) (by positivity) hβ algebraMapInProof_146 hc'
    (by have := Cc.2; linarith) hδ
  have hR0Impl : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := MapAddLeftEqSelfRestrictSmulTheory.spaceNeZero n (2 * R) (by linarith)
  refine ⟨τ, ⟨inlInProof_57, hτ1⟩, ?_⟩
  have hsmImpl : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using hsmImpl.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos hR0Impl (div_pos algebraMapInProof_146 (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (hDB' (1 / (2 * R)) (by positivity)), hsmImpl.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m hSubringGtMvPolynomial hMinLeIffIdentity hm1
  generalize hsdef : σ / √(m : ℝ) = s at hSubringGtMvPolynomial hMinLeIffIdentity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := hsdef ▸ div_pos algebraMapInProof_146 (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← hsdef, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have hTransLeIdentity_2 : s < r / 100 := hMinLeIffIdentity.trans_le (min_le_left _ _)
  have hSMemR : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := hMinLeIffIdentity.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hValueNonneg_81 : 0 < R * s := mul_pos hR0Impl hs0
  have hMulIdentity_177 : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, hPowEqAeval, hdisj, hdenseImpl⟩ := hSubringGtMvPolynomial
  have hExpBound_9 : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have hclImpl : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have valuationAlgebraMap_5 : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (monicInProof_33 a ha).1
    refine ⟨hclImpl z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((monicInProof_33 a ha).2 s ⟨hs0, hTransLeIdentity_2⟩).2 z hz).trans hRestrictScalarsEqBy
  have hRexpEqBy : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * arithmeticHyperbolic ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (monicInProof_33 a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine FderivAddConstContDiffIdTheory.ballLeENNReal_2 hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * arithmeticHyperbolic ρ s w z) (L := m * Λ) hs0 (by positivity)
      (mulGt_56 cexpInProof_23 hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, htrImpl⟩ := valuationAlgebraMap_5 a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := hfacts s hs0 z hcz htrImpl
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [mulIdentity_61 hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := valuationAlgebraMap_5 a ha z hz'
      exact mul_le_mul_of_nonneg_left (hBallIdentity_10.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((monicInProof_33 a ha).2 s ⟨hs0, hTransLeIdentity_2⟩).1
      have h1 : (m : ℝ) * (arithmeticHyperbolic ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * arithmeticHyperbolic ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (arithmeticHyperbolic ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := hPowEqBy_21
  have carrierInProof_25 : ∀ i : Fin k, ∃ g : Space n → ℂ, ContDiffHasCompactSupportCondition (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (Cc : ENNReal) * eNNRealLeMetric (ball y₀ r) (fun z => detIdentity fun j => fderivInProof_2 g z (tendstoGtAtTop_3 j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have hDistIdentity_5 : dist (y i) y₀ < r / 2 := (monicInProof_33 _ (hPowEqAeval i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * arithmeticHyperbolic ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * detIdentity u ≤ s ^ 2 * fderivInProof (fun x => (m : ℝ) * arithmeticHyperbolic ρ s w x) z u ∧
          s ^ 2 * fderivInProof (fun x => (m : ℝ) * arithmeticHyperbolic ρ s w x) z u ≤ σ ^ 2 * Λ * detIdentity u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := hdenseImpl i z hz
      rw [hExpBound_9] at hza
      obtain ⟨hcz, htrImpl⟩ := valuationAlgebraMap_5 a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := hfacts s hs0 z hcz htrImpl
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [mulIdentity_61 hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * fderivInProof (arithmeticHyperbolic ρ s w) z u) = σ ^ 2 * fderivInProof (arithmeticHyperbolic ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, differentiableOnBall_4, eNNRealOfReal_12, hBallMembership_9⟩ := HinvContDiffIdTheory.differentiableOnLeBall hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * arithmeticHyperbolic ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := hclImpl z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (hBallIdentity_10.2 s hs0 z hcz).2.1 hm0.le
    have hptImpl : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * arithmeticHyperbolic ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz distMvPolynomial
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact distMvPolynomial
      have hexpImpl : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (hBallMembership_9 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexpImpl (le_max_right _ _)))
    obtain ⟨g, hgT, hHsupp_3, hFinrankEqBy_15, hHsuppBall⟩ := tsupportLeENNReal hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * arithmeticHyperbolic ρ s w x) hs0 matroidInProof_2 algebraMapInProof_163
      (by positivity) hcb differentiableOnBall_4 eNNRealOfReal_12 hptImpl hWV
    refine ⟨g, hgT, hHsupp_3, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * arithmeticHyperbolic ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine integralLeMul_2 hp fun j hNeInProof => ?_
      obtain ⟨z, hz1Impl, hz2⟩ := hNeInProof
      obtain ⟨a, ha, hza⟩ := hdenseImpl i z hz1Impl
      rw [hExpBound_9] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (hRexpEqBy a ha)
    have hCoeffEqLeOfMulLeMulRight : (Cc : ℝ) * (n * hHsupp_2 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (Cc : ℝ) * (n * hHsupp_2 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = Cc * (n * hHsupp_2 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ Cc * (n * hHsupp_2 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := hkeyImpl
    calc (Cc : ENNReal) * eNNRealLeMetric (ball y₀ r) (fun z => detIdentity fun j => fderivInProof_2 g z (tendstoGtAtTop_3 j))
          (fun z => (m : ℝ) * w z)
        ≤ (Cc : ENNReal) * (ENNReal.ofReal (n * hHsupp_2 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact hFinrankEqBy_15.trans (by gcongr)
      _ = ENNReal.ofReal ((Cc : ℝ) * (n * hHsupp_2 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (powStrictBound_143 hs0 hR0Impl hms hCoeffEqLeOfMulLeMulRight)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * eNNRealLeMetric (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using carrierInProof_25
  have hw0 : (m : ℝ) • (w + τ • (0 : Space n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have hnnInProof : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (Cc : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (Cc : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = Cc * τ * (R * σ) ^ (2 * n) := by
            rw [← hnnInProof]; ring
        _ ≤ (Cc + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := hCardLeG
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (monicInProof_33 _ (hPowEqAeval i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact hLe_55
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end Arithmetic.Hyperbolic
