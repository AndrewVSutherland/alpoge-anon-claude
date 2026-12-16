import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

namespace MatrixGroupsMaxSynthPendingDepthTheory

noncomputable section

def consValTwo_2 (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def consValTwo (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem mvPowerSeriesIdentity (p : Fin 3 → ℂ) :
    p = p 0 • consValTwo ![1, 0, 0] + p 1 • consValTwo ![0, 1, 0] + p 2 • consValTwo ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [consValTwo]

theorem pushIdentity_24 (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : consValTwo_2 g (consValTwo q) = consValTwo (push g q) := by
  ext j; fin_cases j <;> simp [consValTwo_2, push, consValTwo]

theorem addIdentity_722 (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : consValTwo_2 g (p + q) = consValTwo_2 g p + consValTwo_2 g q := by
  ext j; fin_cases j <;> simp [consValTwo_2] <;> ring

theorem finCasesEq_27 (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : consValTwo_2 g (c • p) = c • consValTwo_2 g p := by
  ext j; fin_cases j <;> simp [consValTwo_2] <;> ring

theorem singleIdentity_165 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    singleInProof_8 θ (p + q) = singleInProof_8 θ p + singleInProof_8 θ q := by
  ext j; simp [singleInProof_8, Fin.sum_univ_three]; ring

theorem singleIdentity_126 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    singleInProof_8 θ (c • p) = c • singleInProof_8 θ p := by
  ext j; simp [singleInProof_8, Fin.sum_univ_three]; ring

theorem singleIdentity_162 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    singleInProof_8 θ (consValTwo q) = consValTwo (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [singleInProof_8, consValTwo, Fin.sum_univ_three]

theorem singleIdentity_119 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    singleInProof_8 θ (consValTwo_2 g p) = consValTwo_2 h (singleInProof_8 θ p) := by
  rw [mvPowerSeriesIdentity p]
  simp only [addIdentity_722, finCasesEq_27, singleIdentity_165, singleIdentity_126, pushIdentity_24, singleIdentity_162, hyp]

theorem overIdentity_8 (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : overInProof_10 (c • p) w = c * overInProof_10 p w := by
  simp [overInProof_10]; ring

theorem mulEqOne_105 (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem addNeZero_6 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have himImpl := congrArg Complex.im h
  have hreImpl := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hreImpl
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp himImpl with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at hreImpl
  have hdetImpl := g.det_coe
  rw [Matrix.det_fin_two] at hdetImpl
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast hreImpl
  rw [hc', hd'] at hdetImpl
  simp at hdetImpl

theorem powIdentity_863 (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![algebraMapInProof_7 g z ^ 2, -2 * algebraMapInProof_7 g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • consValTwo_2 g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : algebraMapInProof_7 g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [consValTwo_2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [consValTwo_2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [consValTwo_2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem algebraMapIdentity_483 (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    overInProof_10 (consValTwo_2 h p) (algebraMapInProof_7 h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = overInProof_10 p w := by
  have hd := mulEqOne_105 h
  have e0 : ∀ Z : ℂ, overInProof_10 (consValTwo_2 h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [overInProof_10, consValTwo_2]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : algebraMapInProof_7 h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * algebraMapInProof_7 h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * algebraMapInProof_7 h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [overInProof_10]
  field_simp

theorem algebraMapIdentity_573 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    matrixPowerSeries θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = matrixPowerSeries θ z w := by
  unfold matrixPowerSeries
  rw [powIdentity_863 g hz, singleIdentity_126, singleIdentity_119 θ g h hyp, overIdentity_8, ← algebraMapIdentity_483 h _ hw]
  field_simp

theorem algebraMapEqPow_2 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ HsInProof) :
    modularFormDiscriminant_6 (algebraMapInProof_7 g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * modularFormDiscriminant_6 z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane g τ
  have h2 := (JInvariantUnlikelyIntersections.J.ContinuousOnDslopeCuspFunctionZeroTheory.discriminantIdentity_3 g τ).2
  rw [hτ] at h1 h2
  unfold modularFormDiscriminant_6
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem unfoldPolynomial_4 : PushPolynomialCondition := by
  intro θ g h hyp z hz w hw
  have hgzImpl := addNeZero_6 g hz
  have hHEqEval := addNeZero_6 h hw
  have hP := algebraMapIdentity_573 θ g h hyp hgzImpl hHEqEval
  unfold polynomialInProof_2
  rw [algebraMapEqPow_2 g hz, algebraMapEqPow_2 h hw, ← hP]
  ring

end

end MatrixGroupsMaxSynthPendingDepthTheory

theorem unfoldPolynomial_2 : PushPolynomialCondition := MatrixGroupsMaxSynthPendingDepthTheory.unfoldPolynomial_4

end JInvariantUnlikelyIntersections.I
