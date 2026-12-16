import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.FamZMod

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.AddHaarBallLintegralAddRightTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.LintegralAddRightOfRealOfNonposTheory

variable {n : ℕ}

theorem detIdentityLeCard_2 (y : Space n) : detIdentity y ≤ n * ‖y‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    _ = n * ‖y‖ ^ 2 := by simp

theorem finrankEqMul_2 : Module.finrank ℝ (Space n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem powEqSqrt {t : ℝ} (ht : 0 ≤ t) : t ^ ((n : ℝ) + 1 / 2) = t ^ n * Real.sqrt t := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by positivity), Real.sqrt_zero, mul_zero]
  · rw [Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem differentiableOnLeNorm (hH : SpaceIsOpenCondition) (hn : 0 < n) {R l : ℝ} (hR : 1 < R) (hl : 0 ≤ l) {v : Space n → ℝ}
    (hvImpl : ContinuousAt v 0) {g : Space n → ℂ} (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {M : ENNReal}
    (hM : M ≠ ⊤)
    (hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : Space n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      eNNRealLeMetric (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * detIdentity y + ((n : ℝ) + 1 / 2) * Real.log (detIdentity y + ε ^ 2)) ≤ M) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ h : Space n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      eNNRealLeMetric (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * detIdentity y + ((n : ℝ) + 1 / 2) * Real.log (detIdentity y + ε ^ 2)) ≤ M ∧
      ‖g 0‖ ≤ 2 * ‖h 0‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set a := g 0
  set δ := ‖a‖ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ₁, hSizeLePow, rankOneInProof_2⟩ := Metric.continuousAt_iff.1 hg (δ / 2) (by positivity)
  obtain ⟨ρ₂, hSizeLePow_2, valuationInProof_90⟩ := Metric.continuousAt_iff.1 hvImpl 1 one_pos
  set V := volume.real (ball (0 : Space n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set T := M.toReal
  set k : ℝ := (n : ℝ) + 1 / 2
  set Q := 2 * Real.exp (v 0 + 1) * ((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1) * (T + 1)
  have hQ : 0 < Q := by positivity
  set ε := min (min 1 (min ρ₁ ρ₂)) (δ ^ 2 * V / (2 * Q))
  have hε0 : 0 < ε := by positivity
  have hSubMemPow : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hMinLeLeftIdentity_22 : ε ≤ ρ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMinLeLeftIdentity_21 : ε ≤ ρ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have mulEqZero_2 : ε ≤ δ ^ 2 * V / (2 * Q) := min_le_right _ _
  obtain ⟨h, hh, hENNRealGt⟩ := hex ε ⟨hε0, hSubMemPow⟩
  refine ⟨ε, ⟨hε0, hSubMemPow⟩, h, hh, hENNRealGt, ?_⟩
  set w : Space n → ℝ := fun y => v y - l / 4 * detIdentity y + k * Real.log (detIdentity y + ε ^ 2)
  set B := Real.exp (v 0 + 1) * (((n : ℝ) + 1) * ε ^ 2) ^ k
  have hB : 0 ≤ B := by positivity
  have hptImpl : ∀ z ∈ ball (0 : Space n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) +
        ENNReal.ofReal (δ ^ 2 / 2) := by
    intro z hz
    have hz' : ‖z‖ < ε := mem_ball_zero_iff.1 hz
    have hgzImpl : ‖g z - a‖ < δ / 2 := by
      have := rankOneInProof_2 (show dist z 0 < ρ₁ by rw [dist_zero_right]; linarith)
      rwa [dist_eq_norm] at this
    have hValuationEqOne_3 : v z ≤ v 0 + 1 := by
      have := valuationInProof_90 (show dist z 0 < ρ₂ by rw [dist_zero_right]; linarith)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have hN := valueNonneg_9 z
    have reflInProof_9 : detIdentity z + ε ^ 2 ≤ ((n : ℝ) + 1) * ε ^ 2 := by
      have h1 := detIdentityLeCard_2 z
      have h2 : ‖z‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz'.le 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    have hpos : 0 < detIdentity z + ε ^ 2 := by positivity
    have hIsIntegralIdentity_3 : Real.exp (w z) ≤ B := by
      have : Real.exp (w z) = Real.exp (v z) * Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k := by
        simp only [w]
        rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      have h1 : Real.exp (-(l / 4 * detIdentity z)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (detIdentity z + ε ^ 2) ^ k ≤ (((n : ℝ) + 1) * ε ^ 2) ^ k :=
        Real.rpow_le_rpow hpos.le reflInProof_9 (by positivity)
      calc Real.exp (v z) * Real.exp (-(l / 4 * detIdentity z)) * (detIdentity z + ε ^ 2) ^ k
          ≤ Real.exp (v 0 + 1) * 1 * (((n : ℝ) + 1) * ε ^ 2) ^ k := by
            gcongr
      _ = B := by ring
    have hsq : ‖h z - a‖ ^ 2 ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by
      have : ‖h z - a‖ ≤ ‖g z - h z‖ + ‖g z - a‖ := by
        calc ‖h z - a‖ = ‖(g z - a) - (g z - h z)‖ := by congr 1; ring
          _ ≤ ‖g z - a‖ + ‖g z - h z‖ := norm_sub_le _ _
          _ = ‖g z - h z‖ + ‖g z - a‖ := add_comm _ _
      calc ‖h z - a‖ ^ 2 ≤ (‖g z - h z‖ + ‖g z - a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by nlinarith [sq_nonneg (‖g z - h z‖ - ‖g z - a‖)]
    have hgh : ‖g z - h z‖ ^ 2 ≤ B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
      have e : ‖g z - h z‖ ^ 2 = Real.exp (w z) * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [e]
      refine mul_le_mul_of_nonneg_right hIsIntegralIdentity_3 (by positivity) |>.trans (le_of_eq ?_)
      rw [← e]
    have hfin : ‖h z - a‖ ^ 2 ≤ 2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2 := by
      nlinarith [norm_nonneg (g z - a)]
    calc ENNReal.ofReal (‖h z - a‖ ^ 2) ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2) :=
          ENNReal.ofReal_le_ofReal hfin
      _ ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z))) + ENNReal.ofReal (δ ^ 2 / 2) :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
  have algebraMapInProof_147 := ((hH n (ball 0 R) isOpen_ball).1 (fun z => h z - a) (hh.sub_const a)).2 0 ε hε0
    (ball_subset_ball (by linarith))
  have hint : ∫⁻ z in ball (0 : Space n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space n) ε) := by
    calc ∫⁻ z in ball (0 : Space n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2)
        ≤ ∫⁻ z in ball (0 : Space n) ε, (ENNReal.ofReal (2 * B) *
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + ENNReal.ofReal (δ ^ 2 / 2)) :=
          setLIntegral_mono' measurableSet_ball hptImpl
      _ = ENNReal.ofReal (2 * B) * (∫⁻ z in ball (0 : Space n) ε,
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z))) +
            ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space n) ε) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space n) ε) := by
          gcongr
          exact (lintegral_mono_set (ball_subset_ball (by linarith))).trans hENNRealGt
  have hVolumeEqENNReal_2 : volume (ball (0 : Space n) ε) = ENNReal.ofReal (ε ^ (2 * n) * V) := by
    rw [Measure.addHaar_ball _ _ hε0.le, finrankEqMul_2, ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [V, Measure.real]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hM' : M = ENNReal.ofReal T := (ENNReal.ofReal_toReal hM).symm
  have hOfReal := algebraMapInProof_147.trans hint
  rw [hVolumeEqENNReal_2, hM', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hOfReal
  have hMvPolynomialEqIsomorphic : B = Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * (ε ^ (2 * n) * ε) := by
    simp only [B]
    rw [powEqSqrt (by positivity), mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le, ← pow_mul]
    ring
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have isNilpotentInProof_21 : 0 < ε ^ (2 * n) * V := by positivity
  have hkeyImpl : 2 * B * T ≤ δ ^ 2 / 2 * (ε ^ (2 * n) * V) := by
    rw [hMvPolynomialEqIsomorphic]
    have hPowEqBy_432 : ε * (2 * Q) ≤ δ ^ 2 * V := by
      rw [le_div_iff₀ (by positivity)] at mulEqZero_2
      linarith
    have : 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T ≤ δ ^ 2 / 2 * V := by
      have coefficientNormInProof : T ≤ T + 1 := by linarith
      have hP : 0 ≤ Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε := by positivity
      calc 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T
          ≤ 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * (T + 1) := by gcongr
        _ = ε * (2 * Q) / 2 := by simp only [Q]; ring
        _ ≤ δ ^ 2 * V / 2 := by linarith
        _ = δ ^ 2 / 2 * V := by ring
    have hε2 : 0 ≤ ε ^ (2 * n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hε2]
  have hH0 : ‖h 0 - a‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖h 0 - a‖ ^ 2 * (ε ^ (2 * n) * V) ≤ δ ^ 2 * (ε ^ (2 * n) * V) := by nlinarith
    exact le_of_mul_le_mul_right h1 isNilpotentInProof_21
  have hNormEqBy_10 : ‖h 0 - a‖ ≤ δ := by
    nlinarith [norm_nonneg (h 0 - a)]
  have : ‖a‖ ≤ ‖h 0‖ + ‖h 0 - a‖ := by
    calc ‖a‖ = ‖h 0 - (h 0 - a)‖ := by congr 1; ring
      _ ≤ ‖h 0‖ + ‖h 0 - a‖ := norm_sub_le _ _
  simp only [δ] at hNormEqBy_10
  linarith

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.AddHaarBallLintegralAddRightTheory
