import P.EffectiveAbelianVarieties.RiemannForms.AdjointEqAdj2
import P.EffectiveAbelianVarieties.RiemannForms.MatrixCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open Matrix RealInnerProductSpaceRealInnerSmulTheory ComputableAlgebraicNumbers

private theorem computableFactorial_4 : Computable factorialInProof_17 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := affineHeightIdeal.pow (affineHeightIdeal.add .id (.const 2)) .id
  have hd : Computable factorialInProof_25 :=
    affineHeightIdeal.instFactorialMax (affineHeightIdeal.mul (affineHeightIdeal.instFactorialMax .id) (affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul .id .id) (.const 1)) .id))
  have hi : Computable linearIndependentFintypeCardLe := affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul (affineHeightIdeal.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable factorialInProof_10 := affineHeightIdeal.mul (affineHeightIdeal.mul (.const 2) hi) (affineHeightIdeal.instFactorialMax hi)
  exact affineHeightIdeal.mul (affineHeightIdeal.instFactorialMax .id)
    (affineHeightIdeal.pow (affineHeightIdeal.add (affineHeightIdeal.mul hc (affineHeightIdeal.mul .id (affineHeightIdeal.mul (affineHeightIdeal.mul hd (affineHeightIdeal.mul hc hρ)) hρ))) (.const 1)) .id)

theorem mulEqFactorial : ComputableMatrixCondition := by
  refine ⟨fun t => factorialInProof_17 (t * t), computableFactorial_4.comp (affineHeightIdeal.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he eeImpl => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.adjointEqAdj
  have submoduleMvPolynomial_4 : F.MatrixCondition_6 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (subringMatrix j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := submoduleMvPolynomial_4.adjointEqFactorial
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eeImpl)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (factorialInProof_17 (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy => ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end ExplicitAbelianVarieties
