module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma powEqMul_40 (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * corollariesInProof_6 A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * corollariesInProof_6 A B ![x, 1] 1 =
        4 * (negCubicDiscr A B : ℚ) := by
  simp only [corollariesInProof_6, negCubicDiscr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma valueNeZero_303 (A B : ℤ) (hD : negCubicDiscr A B ≠ 0) (x : ℚ)
    (hV : corollariesInProof_6 A B ![x, 1] 1 = 0) : corollariesInProof_6 A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := powEqMul_40 A B x
  rw [hU, hV] at h
  have : (negCubicDiscr A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma powIdentity_400 (A B : ℤ) (x : ℚ) :
    corollariesInProof_6 A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [corollariesInProof_6]

private lemma powIdentity_395 (A B : ℤ) (x : ℚ) :
    corollariesInProof_6 A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [corollariesInProof_6]

private lemma powIdentity_40 {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [shortWeierstrass] at h1
  linear_combination h1

theorem oneNeZeroXRep : XRepCondition := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : ShortWeierstrassPoint A B)).xRep = (1 : ℚ) • corollariesInProof_6 A B (0 : ShortWeierstrassPoint A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [corollariesInProof_6]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := powIdentity_40 h
    by_cases hn : y = (shortWeierstrass A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, shortWeierstrass] at hn
        linarith
      have hV : corollariesInProof_6 A B ![x, 1] 1 = 0 := by
        rw [powIdentity_400, ← hy, hy0]
        ring
      have hU := valueNeZero_303 A B hD x hV
      refine ⟨(corollariesInProof_6 A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, shortWeierstrass, hy0]
      have hV : corollariesInProof_6 A B ![x, 1] 1 ≠ 0 := by
        rw [powIdentity_400, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(corollariesInProof_6 A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [powIdentity_395, powIdentity_400]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [shortWeierstrass, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end Corollaries
