module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexDistinct
public import P.EllipticGaloisImages.ModularPolynomials.DivisorsAntidiagonal

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem sumLeArithmeticFunction_2 {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ divisorsAntidiagonalBiUnion m, corollariesInProof_29 (ofComplexInProof_2 x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ divisorsAntidiagonalBiUnion m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      corollariesInProof_29 (ofComplexInProof_2 x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := ofComplexDistinct hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ divisorsAntidiagonalBiUnion m, corollariesInProof_29 (ofComplexInProof_2 x τ)
      = ∑ x ∈ divisorsAntidiagonalBiUnion m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hNeInProof : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff hNeInProof, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        sumLeArithmeticFunction hm hτ hτ2 w hw0

end UpperHalfPlaneMatrixGroupsTheory_2
