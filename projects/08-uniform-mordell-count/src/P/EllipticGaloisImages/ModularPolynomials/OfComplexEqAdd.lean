module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplex

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem mulIff_5 {m : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ divisorsAntidiagonalBiUnion m ↔ x.1 * x.2.2 = m ∧ m ≠ 0 ∧ x.2.1 < x.2.2 := by
  obtain ⟨a, b, d⟩ := x
  simp only [divisorsAntidiagonalBiUnion, Finset.mem_biUnion, Nat.mem_divisorsAntidiagonal, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨h, hm⟩, b', hb, rfl, rfl, rfl⟩
    exact ⟨h, hm, hb⟩
  · rintro ⟨h, hm, hb⟩
    exact ⟨a, d, ⟨h, hm⟩, b, hb, rfl, rfl, rfl⟩

theorem ofComplexEqAdd {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m) (τ : ℍ) :
    (ofComplexInProof_2 x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  obtain ⟨h, hm, -⟩ := mulIff_5.1 hx
  have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ hm (by rw [← h, h0, zero_mul])
  have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h0 ↦ hm (by rw [← h, h0, mul_zero])
  rw [ofComplexInProof_2, ofComplex_apply_of_im_pos]
  rw [Complex.div_natCast_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    coe_im, coe_re, zero_mul, add_zero]
  have := τ.im_pos
  positivity

end UpperHalfPlaneMatrixGroupsTheory_2
