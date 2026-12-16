module
public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
noncomputable section
namespace ArithmeticProofFramework.IsProbabilityMeasureMemLpTheory

theorem powIdentity_138 {a b c : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) :
    ∃ p q r : ℝ, p ^ 2 = a ∧ p * q = b ∧ q ^ 2 + r ^ 2 = c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  rcases ha.eq_or_lt with ha0 | hBMembershipEqLtOfLtOfLe
  · subst ha0
    have hb : b = 0 := by
      by_contra hb
      have : (0 : ℝ) ≤ -1 := by convert h (-(c + 1) / (2 * b)) 1 using 1; field_simp; ring
      linarith
    exact ⟨0, 0, √c, by simp, by simp [hb], by simp [Real.sq_sqrt hc]⟩
  · have hd : 0 ≤ c - b ^ 2 / a := by convert h (-b / a) 1 using 1; field_simp; ring
    refine ⟨√a, b / √a, √(c - b ^ 2 / a), Real.sq_sqrt ha, by field_simp [(Real.sqrt_pos.2
        hBMembershipEqLtOfLtOfLe).ne'], ?_⟩
    rw [div_pow, Real.sq_sqrt ha, Real.sq_sqrt hd]
    ring

theorem aevalIdentity_64 (L : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) : L z = L (1, 0) * z.1 + L (0, 1) * z.2 := by
  conv_lhs => rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

section Moments
variable {μ : Measure (ℝ × ℝ)}

theorem memLpInProof_5 (h2 : MemLp id 2 μ) (L : StrongDual ℝ (ℝ × ℝ)) : MemLp L 2 μ :=
  h2.continuousLinearMap_comp L

theorem integralIdentity_17 (h2 : MemLp id 2 μ) (s t : ℝ) :
    ∫ z, (s * z.1 + t * z.2) ^ 2 ∂μ =
      s ^ 2 * ∫ z, z.1 ^ 2 ∂μ + 2 * s * t * ∫ z, z.1 * z.2 ∂μ + t ^ 2 * ∫ z, z.2 ^ 2 ∂μ := by
  have h1 : MemLp (fun z : ℝ × ℝ => z.1) 2 μ := memLpInProof_5 h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2' : MemLp (fun z : ℝ × ℝ => z.2) 2 μ := memLpInProof_5 h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have oneBound_20 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) μ := h1.integrable_mul h2'
  have powStrictBound_4 := h1.integrable_sq
  have e : (fun z : ℝ × ℝ => (s * z.1 + t * z.2) ^ 2) =
      fun z => (s ^ 2 * z.1 ^ 2 + 2 * s * t * (z.1 * z.2)) + t ^ 2 * z.2 ^ 2 := by
    funext z; ring
  rw [e, integral_add ?_ (h2'.integrable_sq.const_mul _), integral_add (powStrictBound_4.const_mul _)
    (oneBound_20.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  exact (powStrictBound_4.const_mul _).add (oneBound_20.const_mul _)

theorem memLpInProof_4 [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) : MemLp f 2 μ := by
  have hg : MemLp (fun z : ℝ × ℝ => 1 + ‖z‖) 2 μ := (memLp_const (1 : ℝ)).add h2.norm
  refine hg.of_le_mul (c := C) hf.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC z

theorem integralBound_8 [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    ∫ z, f z ^ 2 ∂μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
  have powStrictBound_4 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ :=
    (memLpInProof_5 h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_sq
  have powBoundInProof_109 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) μ :=
    (memLpInProof_5 h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_sq
  have hptImpl (z : ℝ × ℝ) : f z ^ 2 ≤ 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) := by
    have hn : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |z.1| |z.2| with hh | hh <;> rw [hh, sq_abs] <;> nlinarith
    have hf2 := mul_self_le_mul_self (abs_nonneg (f z)) (hC z)
    rw [abs_mul_abs_self] at hf2
    nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖z‖)),
      mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
  have oneBound_20 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) μ := powStrictBound_4.add powBoundInProof_109
  calc ∫ z, f z ^ 2 ∂μ ≤ ∫ z, 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) ∂μ :=
        integral_mono (memLpInProof_4 h2 hf hC).integrable_sq
          (((integrable_const (1 : ℝ)).add oneBound_20).const_mul _) hptImpl
    _ = 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) oneBound_20, integral_add powStrictBound_4 powBoundInProof_109]
        simp

end Moments

section Normal
variable (p q r : ℝ)

def triImpl : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ + r •
      ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem triEqAdd (z : ℝ × ℝ) : triImpl p q r z = (p * z.1, q * z.1 + r * z.2) := by
  simp [triImpl]

def measureInProof_5 : Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (triImpl p q r)

instance : IsGaussian (measureInProof_5 p q r) := by
  unfold measureInProof_5; infer_instance

theorem memLpMeasure : MemLp id 2 (measureInProof_5 p q r) := IsGaussian.memLp_two_id

theorem integralEqGaussianReal {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂measureInProof_5 p q r =
      ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [measureInProof_5, integral_map (triImpl p q r).continuous.aemeasurable hf.aestronglyMeasurable]
  simp only [triEqAdd]

theorem charFunDualEqCexp_2 (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = cexp (-((L 1 ^ 2 : ℝ) / 2)) := by
  have e (x : ℝ) : L x = L 1 * x := by simpa [mul_comm] using L.map_smul x 1
  have efImpl : (fun v : ℝ => cexp (L v * I)) = fun v : ℝ => cexp (((L 1 : ℝ) : ℂ) * (v : ℂ) * I) := by
    funext v; rw [e v]; push_cast; rfl
  rw [charFunDual_apply, efImpl, ← charFun_apply_real, charFun_gaussianReal]
  congr 1
  push_cast
  ring

theorem charFunDualEqCexp (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (measureInProof_5 p q r) L =
      cexp (-(((L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 : ℝ) / 2)) := by
  rw [measureInProof_5, charFunDual_map, charFunDual_prod, charFunDualEqCexp_2,
    charFunDualEqCexp_2, ← Complex.exp_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, triEqAdd, mul_one, mul_zero, add_zero, zero_add]
  rw [aevalIdentity_64 L (p, q), aevalIdentity_64 L (0, r)]
  dsimp only
  congr 1
  push_cast
  ring

end Normal

end ArithmeticProofFramework.IsProbabilityMeasureMemLpTheory
