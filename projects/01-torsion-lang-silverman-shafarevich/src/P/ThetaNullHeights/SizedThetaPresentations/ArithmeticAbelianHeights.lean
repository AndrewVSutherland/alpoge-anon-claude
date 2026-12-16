module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def mvPolynomialInProof_465 (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem mvPolynomialEqDegree (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (mvPolynomialInProof_465 m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [mvPolynomialInProof_465, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [mvPolynomialInProof_465, hm]

private theorem mvPolynomialIdentity_304 {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    mvPolynomialInProof_465 (n + m) (f * q) = f * mvPolynomialInProof_465 m q := by
  classical
  ext e
  rw [mvPolynomialEqDegree, coeff_mul, coeff_mul]
  simp only [mvPolynomialEqDegree]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem mvPolynomialIdentity_432 {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    mvPolynomialInProof_276 t d v l = mvPolynomialInProof_465 (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [mvPolynomialInProof_276, mvPolynomialInProof_465, h]

private theorem mulVecEqMvPolynomial {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : IsHomogeneousCondition_8 ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ mvPolynomialInProof_276 tb d v = fun k => mvPolynomialInProof_465 (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, mvPolynomialIdentity_432]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, mvPolynomialIdentity_304 hh]

theorem arithmeticAbelianHeights_202 : MatrixMvPolynomialCondition_27 := by
  intro c B μ κ _ _ ta tb D hD v hvImpl d
  rw [mulVecEqMvPolynomial hD, hvImpl]
  funext k
  simp

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
