import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.DifferentiableOnLeNorm
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.VolumeLeBall

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.LintegralAddRightOfRealOfNonposTheory Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.OneOfOneLeSmoothTransitionTheory
  Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.AddHaarBallLintegralAddRightTheory Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.CoeExpRotationApplyTheory
  Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.DerivExpFderivFunIdTheory

private lemma powLeMin_7 {k l t : ℝ} (hk : 0 < k) (hl : 0 < l) (ht : 0 ≤ t) :
    (1 + t) ^ k ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t) := by
  set a := min 1 (l / (16 * k))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha1Impl : a ≤ 1 := min_le_left _ _
  have hak : a * k ≤ l / 16 := by
    have : a ≤ l / (16 * k) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h1 : 1 + t ≤ a⁻¹ * Real.exp (a * t) := by
    have := Real.add_one_le_exp (a * t)
    rw [le_inv_mul_iff₀ ha]
    nlinarith
  calc (1 + t) ^ k ≤ (a⁻¹ * Real.exp (a * t)) ^ k := Real.rpow_le_rpow (by positivity) h1 hk.le
    _ = a⁻¹ ^ k * Real.exp (a * t * k) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ a⁻¹ ^ k * Real.exp (l / 16 * t) := by
        have := mul_le_mul_of_nonneg_right hak ht
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

private lemma expLeMin {n : ℕ} {k l ε : ℝ} (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (hε : ε ≤ 1) {y z : Space n}
    (hz : z ∈ ball y 1) :
    Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k ≤
      (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
  set t := detIdentity z
  have ht : 0 ≤ t := valueNonneg_9 z
  have hzt := normLeDetIdentity z
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : (t + ε ^ 2) ^ k ≤ (1 + t) ^ k := Real.rpow_le_rpow (by positivity) (by linarith) hk.le
  have h2 := powLeMin_7 hk hl ht
  have hd : ‖y‖ - 1 ≤ ‖z‖ := by
    have := abs_norm_sub_norm_le y z
    have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
    linarith [(abs_le.1 this).2]
  have hs : l / 8 * ‖y‖ ^ 2 - 3 * l / 8 ≤ 3 * l / 16 * t := by
    have hzs : 3 * l / 16 * ‖z‖ ^ 2 ≤ 3 * l / 16 * t := by nlinarith
    by_cases hr : 1 ≤ ‖y‖
    · have : (‖y‖ - 1) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
      nlinarith [sq_nonneg (‖y‖ - 3)]
    · have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [mul_le_mul_of_nonneg_left hy1 hl.le]
  calc Real.exp (-(l / 4 * t)) * (t + ε ^ 2) ^ k
      ≤ Real.exp (-(l / 4 * t)) * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t)) := by
        gcongr
        exact h1.trans h2
    _ = (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (-(3 * l / 16 * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8 + -(l / 8) * ‖y‖ ^ 2) := by
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add]; ring


private lemma eNNRealBound_4 {n : ℕ} {l c k ε : ℝ} {v : Space n → ℝ} {g h : Space n → ℂ} {y z : Space n}
    (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (hSubMemPow : ε ≤ 1) (hz : z ∈ ball y 1)
    (hgb : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c) (hgzImpl : 1 / 4 ≤ detIdentity z → g z = 0) :
    ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)) * Real.exp (-(l / 8) * ‖y‖ ^ 2) *
        (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) := by
  set D := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hsq : ‖h z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by
    have : ‖h z‖ ≤ ‖g z‖ + ‖g z - h z‖ := by
      calc ‖h z‖ = ‖g z - (g z - h z)‖ := by congr 1; ring
        _ ≤ ‖g z‖ + ‖g z - h z‖ := norm_sub_le _ _
    calc ‖h z‖ ^ 2 ≤ (‖g z‖ + ‖g z - h z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by nlinarith [sq_nonneg (‖g z‖ - ‖g z - h z‖)]
  have hg1 : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
    by_cases hAevalDistinct_21 : g z = 0
    · rw [hAevalDistinct_21, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hN : detIdentity z < 1 / 4 := by
        by_contra hN
        exact hAevalDistinct_21 (hgzImpl (le_of_not_gt hN))
      have hznImpl : ‖z‖ ^ 2 < 1 / 4 := (normLeDetIdentity z).trans_lt hN
      have hz1Impl : ‖z‖ < 1 / 2 := by nlinarith [norm_nonneg z]
      have hyz : ‖y‖ < 3 / 2 := by
        have := abs_norm_sub_norm_le y z
        have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
        linarith [(abs_le.1 this).2]
      have logSc : 1 ≤ Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]
        have hy4Impl : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
        exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hy4Impl hl.le])
      calc ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c := hgb
        _ = Real.exp c * 1 := (mul_one _).symm
        _ ≤ Real.exp c * (Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left logSc (Real.exp_pos _).le
        _ = Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring
  have hpos : 0 < detIdentity z + ε ^ 2 := add_pos_of_nonneg_of_pos (valueNonneg_9 z) (pow_pos hε0 2)
  have hsplit : Real.exp (-v z) = Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2))) *
      (Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hdec := expLeMin hk hl hε0 hSubMemPow hz
  have hg2 : ‖g z - h z‖ ^ 2 * Real.exp (-v z) ≤
      D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) := by
    rw [hsplit]
    have hq : 0 ≤ ‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2))) := by
      positivity
    calc ‖g z - h z‖ ^ 2 * (Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2))) *
          (Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k))
        = (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) *
          (Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k) := by ring
      _ ≤ (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) *
          (D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left hdec hq
      _ = _ := by ring
  have hExpBound_18 : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) := by
    have he := Real.exp_pos (-v z)
    have : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * (‖g z‖ ^ 2 * Real.exp (-v z)) + 2 * (‖g z - h z‖ ^ 2 * Real.exp (-v z)) := by
      calc ‖h z‖ ^ 2 * Real.exp (-v z)
          ≤ (2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2) * Real.exp (-v z) :=
            mul_le_mul_of_nonneg_right hsq he.le
        _ = _ := by ring
    linarith
  exact hExpBound_18

theorem expENNReal : ArithmeticHyperbolicCondition_3 := by
  intro hL hH hP principalizationGeometryHypotheses_2 contDiffAtInProof_18 hS n l Λ hn hl
  obtain ⟨sublatticeSub, hCS⟩ := hS n
  obtain ⟨K, hK0, hK⟩ := spaceNonneg (n := n)
  set c : ℝ := |sublatticeSub| * |Λ|
  have hc : 0 ≤ c := by positivity
  set A : ℝ := Real.exp c * (c / 2 + K) ^ 2
  have hA : 0 ≤ A := by positivity
  set M : ENNReal := eNNReal_12 n l A
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMtop : M ≠ ⊤ := by
    simp only [M, eNNReal_12]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)
    exact (Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.IntegrableOnBallOfNormLeRpowTheory.ballLtTop (n := n)
      (by linarith) (by linarith)).ne
  have hMBound_9 : 2 * M ≠ ⊤ := ENNReal.mul_ne_top (by simp) hMtop
  set V : ℝ := volume.real (ball (0 : Space n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set k : ℝ := (n : ℝ) + 1 / 2
  have hk : 0 < k := by positivity
  set D : ℝ := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hD : 0 ≤ D := by positivity
  set E : ℝ := Real.exp (|Λ| * n)
  have hE : 0 < E := Real.exp_pos _
  set σ2 : ℝ := 4 * E / V
  have hσ2 : 0 < σ2 := by positivity
  set B : ℝ := 2 * Real.exp c * Real.exp (l / 2) * V + 2 * D * (2 * M).toReal
  have hB : 0 ≤ B := by positivity
  refine ⟨σ2 * (E / V) * B, ?_⟩
  intro R hR v hvImpl hBallMembership_4
  have hax : detIdentity (tendstoGtAtTop_3 (⟨0, hn⟩ : Fin n)) = 1 := by
    unfold detIdentity tendstoGtAtTop_3
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hΛ : l ≤ Λ := by
    have h0 := hBallMembership_4 0 (mem_ball_self (by linarith)) (tendstoGtAtTop_3 ⟨0, hn⟩)
    rw [hax] at h0
    linarith [h0.1, h0.2]
  have hValueNonneg_23 : 0 < Λ := hl.trans_le hΛ
  have hAbsOfPosIdentity_2 : |Λ| = Λ := abs_of_pos hValueNonneg_23
  have hR3 : ball (0 : Space n) 3 ⊆ ball 0 R := ball_subset_ball hR
  obtain ⟨P, hPc, hPb⟩ := hCS v Λ (hvImpl.mono hR3) fun y hy u => abs_le.2
    ⟨by have := (hBallMembership_4 y (hR3 hy) u).1; nlinarith [valueNonneg_9 u], (hBallMembership_4 y (hR3 hy) u).2⟩
  have hPv : ∀ y ∈ ball (0 : Space n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧
      ∀ u, ‖fderivInProof_2 P y u‖ ≤ c * ‖y‖ * ‖u‖ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hPb y hy
    have hCc : sublatticeSub * Λ ≤ c := by
      simp only [c, hAbsOfPosIdentity_2]
      exact mul_le_mul_of_nonneg_right (le_abs_self sublatticeSub) hValueNonneg_23.le
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCc (sq_nonneg _)), fun u => (h2 u).trans ?_⟩
    have := mul_nonneg (norm_nonneg y) (norm_nonneg u)
    calc sublatticeSub * Λ * ‖y‖ * ‖u‖ = sublatticeSub * Λ * (‖y‖ * ‖u‖) := by ring
      _ ≤ c * (‖y‖ * ‖u‖) := mul_le_mul_of_nonneg_right hCc     this
      _ = c * ‖y‖ * ‖u‖ := by ring
  obtain ⟨torsionPoints, hgb, hgzImpl, hg0⟩ := famZModIdentity_2 hPc hc hK0 hK hPv
  set g := famZMod_3 P
  have hgcImpl : ContDiff ℝ ∞ g := contDiffFamZMod hPc
  have hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : Space n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      eNNRealLeMetric (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * detIdentity y + ((n : ℝ) + 1 / 2) * Real.log (detIdentity y + ε ^ 2)) ≤ 2 * M :=
    fun ε hε => differentiableOnLeENNReal hL hP contDiffAtInProof_18 hl (by linarith) hA hε.1 hvImpl
      (fun y hy u => (hBallMembership_4 y hy u).1) hgcImpl.contDiffOn (fun y _ j => torsionPoints y j)
  have hDivNeZeroDistinct : g 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg0
    simp at hg0
  obtain ⟨ε, hε, h, hh, hENNRealGt, h0⟩ := differentiableOnLeNorm hH hn (by linarith : (1 : ℝ) < R) hl.le
    (hvImpl.continuousOn.continuousAt (ball_mem_nhds 0 (by linarith))) hgcImpl.continuous.continuousAt hDivNeZeroDistinct hMBound_9 hex
  have hContDiffOnIdentity : ContinuousOn h (ball 0 R) := hh.continuousOn
  have hvc : ContinuousOn v (ball 0 R) := hvImpl.continuousOn
  have hsub : ∀ y ∈ ball (0 : Space n) (R - 1), closedBall y 1 ⊆ ball (0 : Space n) R := by
    intro y hy z hz
    rw [mem_ball_zero_iff] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < R := by linarith
  set f : Space n → ℝ := fun z => ‖h z‖ ^ 2 * Real.exp (-v z)
  have rEqZero : ∀ z, 0 ≤ f z := fun z => by simp only [f]; positivity
  have hfc : ContinuousOn f (ball 0 R) :=
    (hContDiffOnIdentity.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hvc.neg)
  have hfi : ∀ y ∈ ball (0 : Space n) (R - 1), IntegrableOn f (ball y 1) := fun y hy =>
    ((hfc.mono (hsub y hy)).integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
  have spanUniv_33 : ∀ y ∈ ball (0 : Space n) (R - 1), f y * V ≤ E * ∫ z in ball y 1, f z := by
    intro y hy
    have hW := expGt_25 hL hH hP isOpen_ball hh hvImpl (fun x hx u => (hBallMembership_4 x hx u).2) y
    have hWcImpl : ContinuousOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) (closedBall y 1) :=
      ((hContDiffOnIdentity.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn (hvc.neg.add (continuousOn_const.mul
        ((contDiffGt (n := n)).continuous.comp (continuous_id.sub continuous_const)).continuousOn)))).mono
        (hsub y hy)
    have h1 := volumeLeBall one_pos hW hWcImpl (hsub y hy)
    have hWyImpl : ‖h y‖ ^ 2 * Real.exp (-v y + Λ * detIdentity (y - y)) = f y := by
      simp [f, detIdentity]
    rw [hWyImpl] at h1
    refine h1.trans ?_
    have coeffReverse : IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * detIdentity (z - y))) (ball y 1) :=
      (hWcImpl.integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
    rw [← integral_const_mul]
    refine setIntegral_mono_on coeffReverse ((hfi y hy).const_mul E) measurableSet_ball fun z hz => ?_
    have hd : detIdentity (z - y) ≤ n := by
      have := detIdentityLeCard_2 (z - y)
      have hz' : ‖z - y‖ < 1 := by rw [← dist_eq_norm]; exact hz
      have : ‖z - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - y)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have he : Real.exp (Λ * detIdentity (z - y)) ≤ E := by
      simp only [E, hAbsOfPosIdentity_2]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hValueNonneg_23.le)
    simp only [f]
    rw [Real.exp_add]
    calc ‖h z‖ ^ 2 * (Real.exp (-v z) * Real.exp (Λ * detIdentity (z - y)))
        = (‖h z‖ ^ 2 * Real.exp (-v z)) * Real.exp (Λ * detIdentity (z - y)) := by ring
      _ ≤ (‖h z‖ ^ 2 * Real.exp (-v z)) * E := mul_le_mul_of_nonneg_left he (by positivity)
      _ = E * (‖h z‖ ^ 2 * Real.exp (-v z)) := by ring
  have hBallSpace : ∀ y ∈ ball (0 : Space n) (R - 1),
      ∫ z in ball y 1, f z = (∫⁻ z in ball y 1, ENNReal.ofReal (f z)).toReal := fun y hy =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall rEqZero) (hfi y hy).aestronglyMeasurable
  have hMetricIdentity_2 : (0 : Space n) ∈ ball (0 : Space n) (R - 1) := mem_ball_self (by linarith)
  have hfz : 1 / 4 ≤ f 0 := by
    have h4 : ‖g 0‖ ^ 2 ≤ 4 * ‖h 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
    have he := Real.exp_pos (-v 0)
    simp only [f]
    nlinarith
  have hlowImpl : V / (4 * E) ≤ (∫⁻ z in ball (0 : Space n) 1, ENNReal.ofReal (f z)).toReal := by
    have h1 := spanUniv_33 0 hMetricIdentity_2
    rw [hBallSpace 0 hMetricIdentity_2] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set σ := Real.sqrt σ2
  have hσ : σ ^ 2 = σ2 := Real.sq_sqrt hσ2.le
  have evalEqNatDegree : ∀ z, ‖(σ : ℂ) * h z‖ ^ 2 * Real.exp (-v z) = σ2 * f z := fun z => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hσ]
    ring
  refine ⟨fun z => (σ : ℂ) * h z, hh.const_mul _, ?_, ?_⟩
  · unfold eNNRealLeMetric
    simp_rw [evalEqNatDegree]
    rw [show (fun z => ENNReal.ofReal (σ2 * f z)) = fun z => ENNReal.ofReal σ2 * ENNReal.ofReal (f z) from
      funext fun z => ENNReal.ofReal_mul hσ2.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set X := ∫⁻ z in ball (0 : Space n) 1, ENNReal.ofReal (f z)
    by_cases hX : X = ⊤
    · rw [hX, ENNReal.mul_top (by simpa using hσ2)]
      exact le_top
    · rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_mul hσ2.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = σ2 * (V / (4 * E)) := by simp only [σ2]; field_simp
        _ ≤ σ2 * X.toReal := mul_le_mul_of_nonneg_left hlowImpl hσ2.le
  · intro y hy
    rw [evalEqNatDegree]
    have hptImpl : ∀ z ∈ ball y 1, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) +
        ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
          Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) := by
      intro z hz
      have hExpBound_18 := eNNRealBound_4 (h := h) hk hl hε.1 hε.2 hz (hgb z) (hgzImpl z)
      calc ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
            2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2))))) := ENNReal.ofReal_le_ofReal hExpBound_18
        _ ≤ _ := by
          refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
          congr 1
          exact ENNReal.ofReal_mul (by positivity)
    have hvol : volume (ball y (1 : ℝ)) = ENNReal.ofReal V := by
      rw [Measure.addHaar_ball_center]
      simp only [V, Measure.real]
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hJImpl : (∫⁻ z in ball y 1, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      calc (∫⁻ z in ball y 1, ENNReal.ofReal (f z))
          ≤ ∫⁻ z in ball y 1, (ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2)))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2))) :=
            setLIntegral_mono' measurableSet_ball fun z hz => (hptImpl z hz).trans (le_of_eq (add_comm _ _))
        _ = ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (∫⁻ z in ball y 1, ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * detIdentity z + k * Real.log (detIdentity z + ε ^ 2))))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * volume (ball y (1 : ℝ)) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_const]
        _ ≤ ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (2 * M) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal V := by
            rw [hvol]
            gcongr
            exact (lintegral_mono_set (ball_subset_closedBall.trans (hsub y hy))).trans hENNRealGt
        _ = ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
            rw [← ENNReal.ofReal_toReal hMBound_9, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            simp only [B]
            ring
    have hJ' := ENNReal.toReal_le_of_le_ofReal (by positivity) hJImpl
    have h1 := spanUniv_33 y hy
    rw [hBallSpace y hy] at h1
    have hfy : f y ≤ E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV]
      nlinarith
    calc σ2 * f y ≤ σ2 * (E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2))) := mul_le_mul_of_nonneg_left hfy hσ2.le
      _ = σ2 * (E / V) * B * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring

end Arithmetic.Hyperbolic
