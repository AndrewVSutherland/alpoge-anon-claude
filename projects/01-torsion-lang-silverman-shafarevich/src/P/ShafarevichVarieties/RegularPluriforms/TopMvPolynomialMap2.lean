import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.AevalIdentity
import P.ShafarevichVarieties.SmallHeightTwists.GeneralLinearGroupAlgebraicClosure
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial Module

theorem topMvPolynomialMap_3 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroTrdegCondition → IsAlgClosedIsHomogeneousCondition_2 → MvPolynomialAlgebraicClosure_3 := by
  intro o existsCastSubmatrix hy constantCoeffEqAdd N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw mvPolynomialInProof_10 tr differentiableOnGtEval
  obtain ⟨t, χ, t1, t2, t3Impl⟩ := hy n p _ R' _ tr differentiableOnGtEval
  obtain ⟨T, submoduleInProof_51, hT⟩ := constantCoeffEqAdd N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) mvPolynomialInProof_10 t1 t3Impl
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := submoduleInProof_51.to_subtype
  obtain ⟨v, hvImpl⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.cardBound K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.sizeRootImpl p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, addMembership, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, e3Impl, e4⟩ := ContainsSpecialLinearCondition_4.subtypeEqAeval (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => addMembership (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, valuationEqMatrix⟩, up⟩ := (existsCastSubmatrix N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have continuousLinearMapInProof := (up R₂ j g2 valuationEqMatrix).1
  have e5 : toAffinePoint ψ (toAffinePoint μ G) = toAffinePoint (algebraMap F L) (ringHomBound G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have e6 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) e3Impl)
  obtain ⟨t', b1Impl, b2Impl⟩ := hT A (toAffinePoint μ G) (map ν χ) L R₂ ψ _ (fun z m => addMembership (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) e6 (e5.symm ▸ continuousLinearMapInProof)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), continuousLinearMapInProof, b1Impl,
    ne_zero_iff.2 ⟨β, ?_⟩, b2Impl, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← e6, coeff_map] at hvImpl
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, addMembership (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext hvImpl)).trans (map_one ψ)))
  rw [map_map, e4, coeff_map]
  by_cases a : α ∈ χ.support
  · exact SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.smoothHypersurfaces_3 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.up SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.aevalIff (SmoothHypersurfaces.FinsuppAntidiagExtRatTheory.ackMembership H1 (by omega))

end ProjectiveVarieties.B
