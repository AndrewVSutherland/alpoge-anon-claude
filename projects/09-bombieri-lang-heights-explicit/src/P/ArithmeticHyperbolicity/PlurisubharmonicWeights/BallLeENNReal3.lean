import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivEqZero
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ENNRealBound2
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivEqZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic.Hyperbolic.InteriorMonoTendstoLintegralOfTheory

open LintegralAddRightRestrictApplyLeTheory

variable {n : ℕ}

theorem ballLeENNReal (hW : SpaceContDiffCondition) {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω)
    {φ₀ φ ψ : Space n → ℝ} (contDiffOnInProof_11 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ fderivInProof φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hBallMembership_4 : ∀ y ∈ Ω, ∀ v, fderivInProof φ₀ y v + 2 * detIdentity (fun j => endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j)) * detIdentity v ≤
      fderivInProof φ y v)
    (η : ℕ → Space n → ℝ) (b : ℝ) (hη : ∀ k, ContDiffHasCompactSupportCondition Ω fun z => (η k z : ℂ))
    (hIccMembership_2 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (fderivInProof_23 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : Space n → Space n) (t : Space n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (eNNRealOfReal_10 : eNNRealLeMetric Ω (fun y => detIdentity (α y)) (φ - ψ) < ⊤) (eNNRealOfReal_9 : eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∫ y in Ω, (∑ j, α y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j k, ∫ y in Ω, (α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have measurableSetInProof_36 : MeasurableSet Ω := mvPowerSeriesPderiv.measurableSet
  have hSupportMembership_2 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have hDifferentiableAtEqDifferentiable_4 : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (hSupportMembership_2 k).differentiable (by simp) y
  set hPowBoundIdentity : ℕ → Space n → Fin n → ℂ := fun k y j => endInProof_2 (fun z => (η k z : ℂ)) y (tendstoGtAtTop_3 j) with hNormLeMul_2
  set hSubmoduleIdentity_50 : ℕ → Space n → Fin n → ℂ := fun k y j => fderivInProof_2 (fun z => (η k z : ℂ)) y (tendstoGtAtTop_3 j) with hCardEqBy_46
  set spaceInProof_47 : ℕ → Space n → Space n := fun k y => (η k y : ℂ) • α y with hIsIntegralEqPolynomial_3
  set idealInProof_2 : ℕ → Space n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * hPowBoundIdentity k y j with mulIdentity_19
  set spaceInProof_52 : ℕ → Fin n → Fin n → Space n → ℂ := fun k j l y => α y l * hSubmoduleIdentity_50 k y j - α y j * hSubmoduleIdentity_50 k y l
    with hKBound_4
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have hContinuousIdentity_19 : ∀ k j, Continuous fun y => hPowBoundIdentity k y j := fun k j => by
    have := hFc k; simp only [hNormLeMul_2, endInProof_2]; fun_prop
  have hContinuousIdentity_15 : ∀ k j, Continuous fun y => hSubmoduleIdentity_50 k y j := fun k j => by
    have := hFc k; simp only [hCardEqBy_46, fderivInProof_2]; fun_prop
  have measurableInProof_45 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable measurableSetInProof_36
  have measurableInProof_43 : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable measurableSetInProof_36
  have hAEStronglyMeasurableIdentity : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (fderivInProof_23 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with hBdefImpl
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((fderivInProof_23 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have hExpEqBy_98 : ∀ y ∈ Ω, ∀ k j, ‖hPowBoundIdentity k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := normLeFderiv (hDifferentiableAtEqDifferentiable_4 k y) (tendstoGtAtTop_3 j)
    have ha := normLeOneInProof_8 j
    calc ‖hPowBoundIdentity k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have hExpEqBy_105 : ∀ y ∈ Ω, ∀ k j, ‖hSubmoduleIdentity_50 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := fderivBound_4 (hDifferentiableAtEqDifferentiable_4 k y) (tendstoGtAtTop_3 j)
    have ha := normLeOneInProof_8 j
    calc ‖hSubmoduleIdentity_50 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have hENNRealNeTop_4 : ∫⁻ y in Ω, ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [eNNRealLeMetric] using eNNRealOfReal_10.ne
  have hNormIdentity_36 : eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [eNNRealLeMetric, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have hENNRealNeTop_5 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← hNormIdentity_36]; exact eNNRealOfReal_9.ne
  have hAEMeasurableGtENNReal : AEMeasurable (fun y => ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (measurableInProof_43.sub measurableInProof_45).neg)
    unfold detIdentity
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hAEStronglyMeasurableIdentity j).norm.pow 2
  have hWithZeroIdentity : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hWithZeroIdentity_2 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have hrtImpl : ∀ k, ∀ y ∈ Ω, ‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (detIdentity (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have hOneBound_22 := hIccMembership_2 k y
    have hs : ‖∑ j, α y j * hPowBoundIdentity k y j‖ ^ 2 ≤ detIdentity (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (sumBound_37 _ _).trans ?_
      gcongr
      · unfold detIdentity; positivity
      · unfold detIdentity
        calc ∑ j, ‖hPowBoundIdentity k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => hExpEqBy_98 y hy k j
          _ = _ := by simp
    have ht1Impl : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hOneBound_22.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) hOneBound_22.2
      exact pow_le_pow_left₀ (mul_nonneg hOneBound_22.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * hPowBoundIdentity k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * hPowBoundIdentity k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have hRealEqTrue : ‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (detIdentity (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := normBoundInProof_81 ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * hPowBoundIdentity k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have he2Impl := Real.exp_pos (-ψ y)
      rw [← hWithZeroIdentity y]
      have hContDiffEqContDiffId : 0 ≤ detIdentity (α y) := by unfold detIdentity; positivity
      have key : ‖idealInProof_2 k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (detIdentity (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (detIdentity (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact hRealEqTrue
  have hExpEqBy_85 : ∀ k j l, ∀ y ∈ Ω, ‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (detIdentity (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := normBoundInProof_81 (α y l * hSubmoduleIdentity_50 k y j) (α y j * hSubmoduleIdentity_50 k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := normLeDetIdentity (α y) l
    have h2 := normLeDetIdentity (α y) j
    have h3 := hExpEqBy_105 y hy k j
    have h4 := hExpEqBy_105 y hy k l
    have hRealEqTrue : ‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (detIdentity (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← hWithZeroIdentity_2 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖spaceInProof_52 k j l y‖ ^ 2 ≤ 4 * B * (detIdentity (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have hContDiffEqContDiffId : 0 ≤ detIdentity (α y) := by unfold detIdentity; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) hContDiffEqContDiffId, mul_le_mul h2 h4 (by positivity) hContDiffEqContDiffId]
      calc _ ≤ 4 * B * (detIdentity (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact hRealEqTrue
  have hAEStronglyMeasurableEqBy : ∀ k, AEStronglyMeasurable (idealInProof_2 k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (hSupportMembership_2 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * hPowBoundIdentity k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable measurableInProof_45.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hAEStronglyMeasurableIdentity j).mul (hContinuousIdentity_19 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have hRealEqTrue := hrtImpl k y hy
    calc ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal hRealEqTrue
      _ = _ := by
        have hContDiffEqContDiffId : 0 ≤ detIdentity (α y) := by unfold detIdentity; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ detIdentity (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have evalRingHomInProof_6 : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (measurableInProof_43.sub (measurableInProof_45.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hENNRealNeTop_5,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hENNRealNeTop_4⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have hRealEqTrue := hExpEqBy_85 k j l y hy
    calc ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal hRealEqTrue
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have hFInProof : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hENNRealNeTop_4
  have hAEStronglyMeasurableIdentity_3 : ∀ k, AEStronglyMeasurable (spaceInProof_47 k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (hSupportMembership_2 k).continuous).aestronglyMeasurable).smul hα
  have hAEStronglyMeasurableIdentity_2 : ∀ k j l, AEStronglyMeasurable (spaceInProof_52 k j l) (volume.restrict Ω) := fun k j l =>
    ((hAEStronglyMeasurableIdentity l).mul (hContinuousIdentity_15 k j).aestronglyMeasurable).sub ((hAEStronglyMeasurableIdentity j).mul (hContinuousIdentity_15 k l).aestronglyMeasurable)
  have hvan : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      spaceInProof_47 k y = 0 ∧ idealInProof_2 k y = 0 ∧ ∀ j l, spaceInProof_52 k j l y = 0 := by
    intro k y hy
    have h2 := fderivEqZero_9 hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [hIsIntegralEqPolynomial_3, h1], by simp [mulIdentity_19, hNormLeMul_2, endInProof_2, h1, h2], fun j l => by simp [hKBound_4, hCardEqBy_46, fderivInProof_2, h2]⟩
  have hSMemPadicAlgCl : ∀ {E : Type} [NormedAddCommGroup E] (f : Space n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff measurableSetInProof_36).2 hf
  have hfin : ∀ (k : ℕ) (f w : Space n → ℝ) (G : Space n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw rEqZero hDerivIdentity_2 hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have hCInclusion := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono hCInclusion)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [rEqZero y fun h' => h (hCInclusion h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' measurableSetInProof_36 fun y hy => ?_
          by_cases hyCImpl : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y hyCImpl
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hDerivIdentity_2 y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [rEqZero y hyCImpl]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have hENNRealNeTop_6 : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hENNRealNeTop_4 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (normLeDetIdentity _ _) (Real.exp_pos _).le))
  have hContinuousOnIdentity_17 : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have hContinuousOnIdentity_20 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have hDetIdentityEqBy_5 : ∀ k y, detIdentity (spaceInProof_47 k y) ≤ detIdentity (α y) := by
    intro k y
    unfold detIdentity
    refine Finset.sum_le_sum fun i _ => ?_
    have := hIccMembership_2 k y
    simp only [hIsIntegralEqPolynomial_3, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (spaceInProof_47 k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set CsImpl := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact CsImpl := (hη k).2.1
    have hCInclusion : CsImpl ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ CsImpl, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (fderivInProof_23 y (hCInclusion hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ CsImpl := fun y hy h => hy (hCInclusion h)
    have ncardInProof_5 : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∫ y, (∑ j, spaceInProof_47 k y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, idealInProof_2 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : Space n → ℂ := fun z => (η k z : ℂ) * θ z with hIcoMembership
      have hContDiffOnIdentity_3 : ContDiffHasCompactSupportCondition Ω θ' := TsupportFderivApplySubsetTsupportTheory.mulGt_72 mvPowerSeriesPderiv (hη k).1.contDiffOn hθ
      have hDifferentiableAtEqDifferentiable : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have hDifferentiableAtIdentity_17 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdel : ∀ y v, endInProof_2 θ' y v = η k y * endInProof_2 θ y v + θ y * endInProof_2 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (hDifferentiableAtIdentity_17 y) (hDifferentiableAtEqDifferentiable y)
        simp only [endInProof_2, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set FInProof : Space n → ℂ := fun y => ∑ j, α y j * (θ y * hPowBoundIdentity k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * hPowBoundIdentity k y j * c) = (∑ j, α y j * hPowBoundIdentity k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have uniformPoints_5 : ∀ y, (∑ j, spaceInProof_47 k y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * endInProof_2 θ' y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - FInProof y := by
        intro y
        have h1 : ∑ j, α y j * endInProof_2 θ' y (tendstoGtAtTop_3 j) =
            ∑ j, spaceInProof_47 k y j * endInProof_2 θ y (tendstoGtAtTop_3 j) + (∑ j, α y j * hPowBoundIdentity k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [hdel, hIsIntegralEqPolynomial_3, hNormLeMul_2, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have powBoundInProof_29 : ∀ y, idealInProof_2 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - FInProof y := by
        intro y
        simp only [hBf, mulIdentity_19, hIcoMembership, hsum, ← E y]
        ring
      have hcomp : ∀ f : Space n → ℂ, ContinuousOn f Ω → ∀ {c : Space n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => integrableGtVolume_3 measurableSetInProof_36 hθ.2.1 hθ.2.2 (hAEStronglyMeasurableIdentity j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (hENNRealNeTop_6 j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable FInProof (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ hContinuousOnIdentity_17 (c := fun y => θ y * hPowBoundIdentity k y j) ((hθ.1.continuous).mul (hContinuousIdentity_19 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have coeffInProof_62 : Integrable (fun y => (∑ j, α y j * endInProof_2 θ' y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => endInProof_2 θ' y (tendstoGtAtTop_3 j) := by
          have := hContDiffOnIdentity_3.1.continuous_fderiv (by simp); simp only [endInProof_2]; fun_prop
        have := integrableGtVolume_3 measurableSetInProof_36 hContDiffOnIdentity_3.2.1 hContDiffOnIdentity_3.2.2 (hAEStronglyMeasurableIdentity j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (hENNRealNeTop_6 j)
          (hc.continuousOn.mul hContinuousOnIdentity_17) (fun y hy => by simp [endInProof_2, fderivEqZero_9 hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := integrableGtVolume_3 measurableSetInProof_36 hContDiffOnIdentity_3.2.1 hContDiffOnIdentity_3.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) hENNRealNeTop_5
          (hContDiffOnIdentity_3.1.continuous.continuousOn.mul hContinuousOnIdentity_20) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, spaceInProof_47 k y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, spaceInProof_47 k y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(hvan k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * endInProof_2 θ' y (tendstoGtAtTop_3 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - FInProof y) := by
            simp_rw [uniformPoints_5]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - FInProof y) := by
            rw [integral_sub coeffInProof_62 hBi, integral_sub hTi hBi, hT θ' hContDiffOnIdentity_3]
        _ = ∫ y in Ω, idealInProof_2 k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [powBoundInProof_29]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(hvan k y (hoff y hy)).2.1]
    have hCardEqCardLeUniv : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j l, ∫ y, spaceInProof_52 k j l y * θ y =
        -∫ y, (spaceInProof_47 k y l * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_47 k y j * fderivInProof_2 θ y (tendstoGtAtTop_3 l)) := by
      intro θ hθ j l
      set θ' : Space n → ℂ := fun z => (η k z : ℂ) * θ z with hIcoMembership
      have hContDiffOnIdentity_3 : ContDiffHasCompactSupportCondition Ω θ' := TsupportFderivApplySubsetTsupportTheory.mulGt_72 mvPowerSeriesPderiv (hη k).1.contDiffOn hθ
      have hDifferentiableAtEqDifferentiable : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have hDifferentiableAtIdentity_17 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, fderivInProof_2 θ' y v = η k y * fderivInProof_2 θ y v + θ y * fderivInProof_2 (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (hDifferentiableAtIdentity_17 y) (hDifferentiableAtEqDifferentiable y)
        simp only [fderivInProof_2, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have finrankEqSubmodule : ∀ y, α y l * fderivInProof_2 θ' y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ' y (tendstoGtAtTop_3 l) =
          (spaceInProof_47 k y l * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_47 k y j * fderivInProof_2 θ y (tendstoGtAtTop_3 l)) + spaceInProof_52 k j l y * θ y := by
        intro y; simp only [hdb, hIsIntegralEqPolynomial_3, hKBound_4, hCardEqBy_46, Pi.smul_apply, smul_eq_mul]; ring
      have hContinuousIdentity_6 : ∀ i, Continuous fun y => fderivInProof_2 θ y (tendstoGtAtTop_3 i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [fderivInProof_2]; fun_prop
      have hPowerSeriesIdentity_3 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (hSupportMembership_2 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => spaceInProof_47 k y a * fderivInProof_2 θ y (tendstoGtAtTop_3 b)) (volume.restrict Ω) := by
        intro a b
        have := integrableGtVolume_3 measurableSetInProof_36 hθ.2.1 hθ.2.2 (hAEStronglyMeasurableIdentity a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (hENNRealNeTop_6 a) ((hPowerSeriesIdentity_3.mul (hContinuousIdentity_6 b)).continuousOn)
          (fun y hy => by simp [fderivInProof_2, fderivEqZero_9 hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * fderivInProof_2 θ y (tendstoGtAtTop_3 b)) = ((η k y : ℂ) • α y) a * fderivInProof_2 θ y (tendstoGtAtTop_3 b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have hQ1Impl : ∀ a b, Integrable (fun y => α y a * hSubmoduleIdentity_50 k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := integrableGtVolume_3 measurableSetInProof_36 hθ.2.1 hθ.2.2 (hAEStronglyMeasurableIdentity a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (hENNRealNeTop_6 a) (((hContinuousIdentity_15 k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (hSubmoduleIdentity_50 k y b * θ y) = α y a * hSubmoduleIdentity_50 k y b * θ y
        ring
      have hPi : Integrable (fun y => spaceInProof_47 k y l * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_47 k y j * fderivInProof_2 θ y (tendstoGtAtTop_3 l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => spaceInProof_52 k j l y * θ y) (volume.restrict Ω) :=
        ((hQ1Impl l j).sub (hQ1Impl j l)).congr (ae_of_all _ fun y => by
          show α y l * hSubmoduleIdentity_50 k y j * θ y - α y j * hSubmoduleIdentity_50 k y l * θ y = (α y l * hSubmoduleIdentity_50 k y j - α y j * hSubmoduleIdentity_50 k y l) * θ y
          ring)
      have h0 := hS θ' hContDiffOnIdentity_3 j l
      simp_rw [finrankEqSubmodule] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, spaceInProof_52 k j l y * θ y = ∫ y, spaceInProof_52 k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(hvan k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (spaceInProof_47 k y l * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_47 k y j * fderivInProof_2 θ y (tendstoGtAtTop_3 l)) =
          ∫ y, (spaceInProof_47 k y l * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - spaceInProof_47 k y j * fderivInProof_2 θ y (tendstoGtAtTop_3 l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(hvan k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := HasFiniteIntegralAemeasurableFunTheory.eNNRealBound_24 hW mvPowerSeriesPderiv contDiffOnInProof_11 hφ₀ hφ hψ hBallMembership_4 hC hCInclusion (hη K) hK (spaceInProof_47 k) (idealInProof_2 k) (spaceInProof_52 k)
      (hSMemPadicAlgCl _ (hAEStronglyMeasurableIdentity_3 k) fun y hy => (hvan k y (hoff y hy)).1)
      (hSMemPadicAlgCl _ (hAEStronglyMeasurableEqBy k) fun y hy => (hvan k y (hoff y hy)).2.1)
      (fun j l => hSMemPadicAlgCl _ (hAEStronglyMeasurableIdentity_2 k j l) fun y hy => (hvan k y (hoff y hy)).2.2 j l)
      (fun y hy => (hvan k y hy).1) (fun y hy => (hvan k y hy).2.1) (fun y hy j l => (hvan k y hy).2.2 j l)
      (hfin k (fun y => detIdentity (spaceInProof_47 k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(hvan k y hy).1, detIdentity])
        (fun y => by unfold detIdentity; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hDetIdentityEqBy_5 k y) (Real.exp_pos _).le))
        hENNRealNeTop_4)
      (hfin k (fun y => ‖idealInProof_2 k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(hvan k y hy).2.1]) (fun y => by positivity) (hbt k) evalRingHomInProof_6)
      (fun j l => hfin k (fun y => ‖spaceInProof_52 k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(hvan k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) hFInProof)
      ncardInProof_5 hCardEqCardLeUniv
    have toΩ : ∀ f : Space n → ENNReal, (∀ y ∉ CsImpl, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (hCInclusion h'))).symm
    rw [toΩ _ (fun y hy => by simp [(hvan k y hy).1, fderivInProof]),
      toΩ _ (fun y hy => by simp [(hvan k y hy).2.1])] at key
    have hENNRealIdentity_12 : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(hvan k y hy).2.2 j l])
    simp only [hENNRealIdentity_12] at key
    exact key
  have eNNRealLeB : ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (fderivInProof φ₀ y (spaceInProof_47 k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (fderivInProof φ₀ y (spaceInProof_47 k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have hAEStronglyMeasurableIdentity_3 : AEStronglyMeasurable (spaceInProof_47 k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (hSupportMembership_2 k).continuous).aestronglyMeasurable).smul hα
      have := (aEStronglyMeasurableGtFderiv mvPowerSeriesPderiv contDiffOnInProof_11 hAEStronglyMeasurableIdentity_3).mul (Real.continuous_exp.comp_aestronglyMeasurable measurableInProof_43.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (fderivInProof φ₀ y (spaceInProof_47 k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSetInProof_36 fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [hIsIntegralEqPolynomial_3, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have hTendstoGtENNReal : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [hNormIdentity_36]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((hAEStronglyMeasurableEqBy k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (measurableInProof_43.sub (measurableInProof_45.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem measurableSetInProof_36 fun y hy => ?_
      exact hbt k y hy
    · exact evalRingHomInProof_6
    · refine ae_restrict_of_forall_mem measurableSetInProof_36 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [mulIdentity_19, hNormLeMul_2, endInProof_2, hk.1, hk.2]
  have hTendstoGtENNReal_2 : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (detIdentity (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable measurableInProof_43.neg)
      · exact (hAEStronglyMeasurableIdentity l).mul (hContinuousIdentity_15 k j).aestronglyMeasurable
      · exact (hAEStronglyMeasurableIdentity j).mul (hContinuousIdentity_15 k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem measurableSetInProof_36 fun y hy => ?_
      exact hbg k j l y hy
    · exact hFInProof
    · refine ae_restrict_of_forall_mem measurableSetInProof_36 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [hKBound_4, hCardEqBy_46, fderivInProof_2, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * eNNRealLeMetric Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul hTendstoGtENNReal (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => hTendstoGtENNReal_2 j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := eNNRealLeB
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖idealInProof_2 k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖spaceInProof_52 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end Arithmetic.Hyperbolic.InteriorMonoTendstoLintegralOfTheory
