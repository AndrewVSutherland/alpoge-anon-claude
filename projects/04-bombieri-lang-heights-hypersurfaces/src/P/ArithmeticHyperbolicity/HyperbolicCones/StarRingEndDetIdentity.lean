import P.ArithmeticHyperbolicity.HyperbolicCones.Regular

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.OneImContDiffWithinAtTheory

variable {N : ℕ}

noncomputable def starRingEndDetIdentity (i : Fin N × Fin N × Bool) (y : Space N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / detIdentity y

private theorem normIdentity_3 (c : ℂ) (y : Space N) : detIdentity (c • y) = ‖c‖ ^ 2 * detIdentity y := by
  simp [detIdentity, Finset.mul_sum, mul_pow]

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem normLeDetIdentity (y : Space N) (k : Fin N) : ‖y k‖ ^ 2 ≤ detIdentity y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem contDiffGt : ContDiff ℝ ∞ (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem contDiffGtStarRingEnd (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : Space N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : Space N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem contDiffAtDiv (i : Fin N × Fin N × Bool) : ContDiffOnCondition (starRingEndDetIdentity i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((contDiffGtStarRingEnd i).contDiffAt.div (f := fun y : Space N => _) contDiffGt.contDiffAt
      (arithmeticPos_2 (by simpa using hy)).ne').contDiffWithinAt
  · unfold starRingEndDetIdentity
    rw [normIdentity_3]
    have hc2Impl : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ hc2Impl]

theorem oneBound_128 (i : Fin N × Fin N × Bool) (y : Space N) : |starRingEndDetIdentity i y| ≤ 1 := by
  unfold starRingEndDetIdentity
  rcases eq_or_ne y 0 with rfl | hy
  · simp [detIdentity]
  have hp := arithmeticPos_2 hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := normLeDetIdentity y i.1
  have h2 := normLeDetIdentity y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem sumEqOne_3 (y : Space N) (hy : y ≠ 0) : ∑ k, starRingEndDetIdentity (k, k, false) y = 1 := by
  unfold starRingEndDetIdentity
  rw [← Finset.sum_div, div_eq_one_iff_eq (arithmeticPos_2 hy).ne']
  unfold detIdentity
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem addEqMul_75 (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem starRingEndIdentity_27 (x w y : Space N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * starRingEndDetIdentity i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / detIdentity y := by
  unfold starRingEndDetIdentity
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), addEqMul_75]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem sumEqFderiv (x w : Space N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * starRingEndDetIdentity i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * starRingEndDetIdentity i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [starRingEndIdentity_27, hw]
    simp
  intro V
  simp_rw [starRingEndIdentity_27]
  let A : Space N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : Space N →L[ℝ] ℂ)
  let B : Space N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : Space N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := arithmeticPos_2 hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have hprodImpl := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x hprodImpl
  have hinv : DifferentiableAt ℝ (fun y => (detIdentity y)⁻¹) x :=
    ((contDiffGt.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have coeffInProof_52 := hnum.mul hinv.hasFDerivAt
  have hfunImpl : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / detIdentity y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (detIdentity y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [hfunImpl, coeffInProof_52.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (detIdentity x : ℂ) := by
    simp only [dotProduct, detIdentity, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem existsSpace_2 {m : ℕ} (v : Fin m → Space N) (hvImpl : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : Space N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have mulLeAdd : (Matrix.of v).row = v := rfl
    rw [mulLeAdd, finrank_span_eq_card hvImpl, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end Arithmetic.Hyperbolic.OneImContDiffWithinAtTheory
