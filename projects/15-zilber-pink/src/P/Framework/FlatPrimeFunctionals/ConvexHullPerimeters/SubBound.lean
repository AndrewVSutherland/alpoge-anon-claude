module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeEqMax

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

private theorem mulEqY_2 {K : Set EuclideanPlane} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (valueEqZero_7 K) MeasureTheory.volume a b :=
  (continuousInProof_3 hK).intervalIntegrable a b

theorem integralBound_4 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integralIdentity_10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem mulLeIntegral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integralBound_4 hab continuous_const hf h

theorem cosSinEqSin_2 (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, cosSin θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [cosSin]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem cosSinEqZero_2 (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, cosSin θ p = 0 := by
  simp [cosSinEqSin_2]

theorem cosSinEqMul (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, cosSin θ p = 2 * p 1 := by
  rw [cosSinEqSin_2]; norm_num; ring

theorem cosSinEqMul_2 (p : EuclideanPlane) : ∫ θ in π..2 * π, cosSin θ p = -(2 * p 1) := by
  rw [cosSinEqSin_2]; norm_num; ring

theorem cosSinEqSin (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, cosSin θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, normEqPow]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, cosSin]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem cosSinEqNorm (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |cosSin θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := cosSinEqSin d
  have hper : Function.Periodic (fun θ => |cosSin θ d|) π := fun θ => by simp [cosSinIdentity_2]
  rw [hper.intervalIntegral_add_eq a φ, integralIdentity_10 (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem maxEqSin (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (cosSin θ p) (cosSin θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (cosSin θ p) (cosSin θ q) =
      (cosSin θ (p + q) + |cosSin θ (p - q)|) / 2 := fun θ => by
    rw [cosSinIdentity_3, cosSinIdentity]; grind
  simp only [h]
  rw [integral_div, integral_add ((continuousGtCosSin _).intervalIntegrable _ _)
    ((continuousGtCosSin _).abs.intervalIntegrable _ _), cosSinEqSin_2, cosSinEqNorm,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem maxEqDist (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (cosSin θ p) (cosSin θ q) = 2 * dist p q := by
  have hc := ((continuousGtCosSin p).max (continuousGtCosSin q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := maxEqSin p q 0
  have h1 := maxEqSin p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem mulEqIntegral_2 {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * sinInProof K = (∫ θ in a..a + π, valueEqZero_7 K θ) + ∫ θ in a + π..a + π + π, valueEqZero_7 K θ := by
  rw [integral_add_adjacent_intervals (mulEqY_2 hK _ _) (mulEqY_2 hK _ _),
    add_assoc, ← two_mul, ← (periodicInProof K).intervalIntegral_add_eq 0 a, zero_add, sinInProof]
  ring

theorem mulEqIntegral {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * sinInProof K = ∫ θ in (0 : ℝ)..0 + π, (valueEqZero_7 K θ + valueEqZero_7 K (θ + π)) := by
  have hc := continuousInProof_3 hK
  rw [integral_add (g := fun θ => valueEqZero_7 K (θ + π)) (mulEqY_2 hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (valueEqZero_7 K), mulEqIntegral_2 hK 0]

theorem addBound_65 {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlane)
    (δ : ℝ) (h : ∀ θ, valueEqZero_7 K θ ≤ valueEqZero_7 K' θ + cosSin θ p + δ) : sinInProof K ≤ sinInProof K' + π * δ := by
  have hd := (continuousGtCosSin p).intervalIntegrable (μ := MeasureTheory.volume)
  have := integralBound_4 (a := 0) (b := 2 * π) (by positivity) (continuousInProof_3 hK)
    (((continuousInProof_3 hK').add (continuousGtCosSin p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((mulEqY_2 hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (mulEqY_2 hK' _ _) (hd _ _), cosSinEqZero_2, integral_const] at this
  simp only [sinInProof, smul_eq_mul] at this ⊢
  linarith

theorem subBound_13 {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, valueEqZero_7 A θ - valueEqZero_7 B θ ≤ valueEqZero_7 C θ - valueEqZero_7 D θ) :
    sinInProof A - sinInProof B ≤ sinInProof C - sinInProof D := by
  have := integralBound_4 (a := 0) (b := 2 * π) (by positivity)
    ((continuousInProof_3 hA).sub (continuousInProof_3 hB)) ((continuousInProof_3 hC).sub (continuousInProof_3 hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (mulEqY_2 hA _ _) (mulEqY_2 hB _ _), integral_sub (mulEqY_2 hC _ _) (mulEqY_2 hD _ _)] at this
  simp only [sinInProof]
  linarith

end ArithmeticProofFramework.FlatRealization.SinCosTheory
