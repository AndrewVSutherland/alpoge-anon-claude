module

public import P.EllipticGaloisImages.ModularPolynomials.ExistsModularGroupExistsSmulMemFd
public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem ofComplexDistinct {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      corollariesInProof_29 (ofComplexInProof_2 x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := existsModularGroupExistsSmulMemFd (ofComplexInProof_2 x τ)
  obtain ⟨sumBound, hm, -⟩ := mulIff_5.mp hx
  have hd0Impl : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← sumBound, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd0Impl
  have hτ' := ofComplexEqAdd hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (ofComplexInProof_2 x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have himImpl : (ofComplexInProof_2 x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have hdetImpl := γ.det_coe
    rw [Matrix.det_fin_two] at hdetImpl
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at hdetImpl
    simp at hdetImpl
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (ofComplexInProof_2 x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (ofComplexInProof_2 x τ) = denom γ (ofComplexInProof_2 x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, himImpl, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← sumBound]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast hd0Impl
    push_cast
    field_simp
    rfl

end UpperHalfPlaneMatrixGroupsTheory_2
