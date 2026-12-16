import P.FaltingsHeightBounds.GaussValuationExtensions.DistribSMulToAddMonoidHomApply

namespace Arithmetic.AbelianHeights.Dual

theorem hMHE : FilterConditionCondition_20 := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' hEImpl hτ' hT σ z w hzw
  have t := BijectiveConditionDenseRange.tor hM hE hτ
  have t' := BijectiveConditionDenseRange.tor hM' hEImpl hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap AlgebraicClosureCarrier ℂ) = algebraMap AlgebraicClosureCarrier ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, hNeInProof, hp⟩ := t.bGt t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (BijectiveConditionDenseRange.addSubgroupIff_10 _).2 (hT z fun j => (BijectiveConditionDenseRange.addSubgroupIff_10 _).1 (hz j))) w
  choose κ hκ using hzw
  have infinitePlaceInProof : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := ChartsAndUniformization.LimitsEvalMonomialTheory.mvPolynomialEqEval_9 (ι := fun _ : J => CharZeroDerivationRankGermData g M) (algebraMap AlgebraicClosureCarrier ℂ) infinitePlaceInProof d
  beta_reduce at hNeInProof hp
  obtain ⟨zeroLocusGt, hcz⟩ := hp z
  obtain ⟨padicIntDistinct, algebraMapInProof_149⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap AlgebraicClosureCarrier ℂ) (fun s => expInProof_2 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap AlgebraicClosureCarrier ℂ) (fun s => expInProof_2 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap AlgebraicClosureCarrier ℂ)
      (fun s : (Σ _ : J, CharZeroDerivationRankGermData g M) => expInProof_2 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap AlgebraicClosureCarrier ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have hCoeToContinuousLinearMap : σ zeroLocusGt ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply hNeInProof
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ zeroLocusGt)⁻¹ * (s * padicIntDistinct), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun algebraMapInProof_149 k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end Arithmetic.AbelianHeights.Dual
