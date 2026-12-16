import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.CircleAverageEqIntegralAddTheory

open Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma normIdentity_3 (c : ℂ) (V : Space N) : detIdentity (c • V) = ‖c‖ ^ 2 * detIdentity V := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma detIdentityIdentity_27 (W V : Space N) : detIdentity (W + V) + detIdentity (W - V) = 2 * detIdentity W + 2 * detIdentity V := by
  simp only [detIdentity, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma normIdentity_110 (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem arithmeticHyperbolicEq (y V : Space N) (c : ℂ) : measurableEqCons y (c • V) = ‖c‖ ^ 2 * measurableEqCons y V := by
  simp only [measurableEqCons, normIdentity_3, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma addIdentity_821 (y W V : Space N) :
    measurableEqCons y (W + V) + measurableEqCons y (W - V) = 2 * measurableEqCons y W + 2 * measurableEqCons y V := by
  have hn := detIdentityIdentity_27 W V
  have hd := normIdentity_110 (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [measurableEqCons, div_eq_mul_inv]
  linear_combination (detIdentity y * (detIdentity y ^ 2)⁻¹) * hn - (detIdentity y ^ 2)⁻¹ * hd

private lemma continuousGt_28 (y : Space N) : Continuous fun V : Space N => measurableEqCons y V := by
  unfold measurableEqCons detIdentity
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma circleAverageIdentity_3 (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem circleIntegrableEqPow (y W U : Space N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => measurableEqCons y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => measurableEqCons y (W + t • U)) 0 s = measurableEqCons y W + s ^ 2 * measurableEqCons y U := by
  set f : ℂ → ℝ := fun t => measurableEqCons y (W + t • U) with hf
  have hcont : Continuous f := (continuousGt_28 y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * measurableEqCons y W + 2 * s ^ 2 * measurableEqCons y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have htsImpl : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = measurableEqCons y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [addIdentity_821, arithmeticHyperbolicEq, htsImpl, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    circleAverageIdentity_3 f s] at hsum
  linarith

theorem powLeAdd_11 {y W U : Space N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (hSphereMembership : ∀ t ∈ sphere (0 : ℂ) |s|, measurableEqCons y (W + t • U) - c t - ε * e t ≤ G + θ)
    (hCircleAverageLePow : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (hCircleAverageLePow_2 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    measurableEqCons y W + s ^ 2 * measurableEqCons y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, realInProof_78⟩ := circleIntegrableEqPow y W U s
  have hKerSubschemeIsoIdentity : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => measurableEqCons y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => measurableEqCons y (W + t • U) - c t - ε * e t) 0 s := hfc.sub hKerSubschemeIsoIdentity
  have hle := Real.circleAverage_mono_on_of_le_circle hg hSphereMembership
  rw [Real.circleAverage_fun_sub hfc hKerSubschemeIsoIdentity, Real.circleAverage_fun_sub hf hc, realInProof_78] at hle
  have hsmImpl : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [hsmImpl] at hle
  have := mul_le_mul_of_nonneg_left hCircleAverageLePow_2 hε
  linarith

end Arithmetic.Hyperbolic.CircleAverageEqIntegralAddTheory
