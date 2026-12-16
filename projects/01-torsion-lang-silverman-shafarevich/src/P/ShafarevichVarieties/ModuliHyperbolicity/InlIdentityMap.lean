import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville

open Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge

theorem inlIdentityMap : BijectiveInlIdentityCondition → NormedAddCommGroupInnerProduct_7 → MatrixCommuteCondition_2 → MatrixCommuteCondition := by
  intro polynomialMvPolynomial_3 gp isUnitComap r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, g0Impl, -, -, g1, -⟩ := gp _ p fun b => inlIdentity (x b)
  have a := g1 fun a => inlIdentity (V * N a * Uᴴ)
  have e : (of fun a b => ⟪inlIdentity (V * N a * Uᴴ), inlIdentity (x b)⟫_ℂ) = of fun a b => ⟪inlIdentity (N a), inlIdentity (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((polynomialMvPolynomial_3 r).2 _ _).1, ((polynomialMvPolynomial_3 r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖inlIdentity (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖inlIdentity T‖ ^ 4 - ‖inlIdentity (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := isUnitComap r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b g0Impl)

end SmoothHypersurfaces.Hodge
