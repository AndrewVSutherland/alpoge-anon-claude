import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.AntilipschitzIsBoundedPreimageTheory
open Matrix MonodromyFramework MonodromyFramework.AlgImpl MonodromyFramework.ExistsGtDetOneAddMulCommTheory W

theorem mulVecLinRestrictScalarsEq (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) : existsFderivContDiff D = c.N := by
  let R := reLmCompLeft D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (lieIdentity_3 (mulVecMulVecMemEq c v)).2, ← (lieIdentity_3 (mulVecMulVecMemEq c w)).2]
    exact congrArg _ e)
  have coeffIffRange : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (lieIdentity_3 (mulVecMulVecMemEq c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := ExistsGtDetOneAddMulCommTheory.isUnitGtElim c hc ce (Lie.xiImpl D.L D.y₀ b)
    exact ⟨w, by show reLmCompLeft _ (c.B *ᵥ w) = b; rw [hw, xIdentity_16 (comapIdentityEqLie hb), Lie.xiImpl, comapIdentityEqA]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [coeffIffRange, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem adjoinIffDetMatrix (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (addBound_2 : BasisDifferentiableCondition) : ElimMvPolynomialCondition := by
  intro D
  obtain ⟨c, -⟩ := addBound_2 D
  have hN := mulVecLinRestrictScalarsEq hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => xIdentity_16 (mulVecMulVecMemEq c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => ExistsGtDetOneAddMulCommTheory.isUnitGtElim c hc ce (β i)
  have hPowEqLeMulOfOneLeLeft : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((hPowEqLeMulOfOneLeLeft v).symm.trans (congrArg _ e)).trans (hPowEqLeMulOfOneLeLeft v'))) (by simp [hN])).toContinuousLinearEquiv
  have hSumIdentity_81 : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := hPowEqLeMulOfOneLeLeft
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v hvImpl => by
    rw [← (c.bij.2 _ (c.bij.1 _ hvImpl).1).2.2, (c.bij.1 _ hvImpl).2, hSumIdentity_81]
  have hO : submoduleInProof D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (hSumIdentity_81 v).symm))]
    exact (c.bij.2 y hy).1, fun hvImpl => ⟨_, (c.bij.1 _ hvImpl).1, e1 v hvImpl⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.analyticAtGtPolynomial.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v hvImpl => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.analyticAtGtPolynomial.2, fun y hy => ?_⟩
  · rw [mvPolynomialEqAeval, ← e1 v hvImpl]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ hvImpl).1
  · rw [← hSumIdentity_81, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end PureShimura.AlgebraicCoordinates.AntilipschitzIsBoundedPreimageTheory
