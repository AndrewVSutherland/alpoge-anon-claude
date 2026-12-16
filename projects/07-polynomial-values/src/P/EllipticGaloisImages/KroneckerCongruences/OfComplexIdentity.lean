module
public import P.EllipticGaloisImages.KroneckerCongruences.PeriodPair

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped MatrixGroups

private theorem cIdentity_45 {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  have hc : c = 0 := by
    rcases mul_eq_zero.1 himImpl with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem addNeZero_22 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := cIdentity_45 h
  have hdetImpl := g.2
  rw [Matrix.det_fin_two] at hdetImpl
  simp [h0, h1] at hdetImpl

private theorem matrixIdentity_1316 (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    matrixInProof_134 l B 1 0 = 0 ∧ matrixInProof_134 l B 1 1 ≠ 0 := by
  cases B <;> simp [matrixInProof_134, hl.ne']

private theorem ofComplexEqMatrix_2 {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((ofComplexInProof l B τ : ℍ) : ℂ) =
      (((matrixInProof_134 l B 0 0 : ℤ) : ℂ) * τ + ((matrixInProof_134 l B 0 1 : ℤ) : ℂ)) /
        (((matrixInProof_134 l B 1 0 : ℤ) : ℂ) * τ + ((matrixInProof_134 l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have himImpl : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [ofComplexInProof, matrixInProof_134]
    rw [ofComplex_apply_of_im_pos himImpl]
    simp
  | some k =>
    have himImpl : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [ofComplexInProof, matrixInProof_134]
    rw [ofComplex_apply_of_im_pos himImpl]
    simp

private theorem addIdentity_931 (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem ofComplexIdentity_8 {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : matrixInProof_134 l B * g.1 = γ.1 * matrixInProof_134 l B') (τ : ℍ) :
    ofComplexInProof l B (g • τ) = γ • ofComplexInProof l B' τ := by
  have hB' : ((matrixInProof_134 l B' 1 0 : ℤ) : ℂ) * τ + ((matrixInProof_134 l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := matrixIdentity_1316 l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [ofComplexEqMatrix_2 hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    ofComplexEqMatrix_2 hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [addIdentity_931 _ _ _ (addNeZero_22 g τ), addIdentity_931 _ _ _ hB', h]

end Corollaries
