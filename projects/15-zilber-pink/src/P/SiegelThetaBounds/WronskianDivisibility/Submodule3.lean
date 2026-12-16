import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicIndependentIffTranscendentalMemSpanFiniteOfMemSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
open Matrix Complex MvPolynomial PureShimura PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H
open PureShimura.HeckeWronskians hiding IsAlgebraicSubringCondition
open PureShimura.HeckeWronskians.P
open PureShimura.AdelicGaloisAction (pderivDivisibility SL SubringPderivDivisibilityCondition MinpolyIdentityPderivDivisibility expSym_2 isSymmInProof expSym_3 expSym_5 expSym_4)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard aevalIdentity_11)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open scoped IntermediateField

theorem submoduleInProof_172 (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) (g : PureShimuraBounds.submoduleInProof_11.MeasurableConditionSubsemiringDep) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (wz : MinpolyIdentityPderivDivisibility) (pc : AdelicGaloisAction.submoduleInProof_14)
    (hk : AdelicGaloisAction.YPairCondition) : PureShimuraBounds.submoduleInProof_11.PtsTailGtCondition := fun F D C R k hI fkImpl => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, i1Impl, e⟩ := (kf R sd.1).2.2.2
  have mvPolynomialInProof_7 : IsIntegralSubgroupCondition C θ := ⟨i1Impl, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | PureShimuraBounds.IsAlgebraicSubringCondition R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq mvPolynomialInProof_7 e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have kkImpl : ∀ γ x, D.castGt γ x ^ k = D.castGt γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.subMembership 3, ∀ x ∈ D.X, D.castGt (adjoinEqA D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.subMembership 3, ∀ x ∈ D.X, D.castGt (adjoinEqA D γ) x ^ k = D.castGt (adjoinEqA D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((fkImpl i).2 γ a x b).symm.trans ((subringGt w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, polynomialMvPolynomial C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ mvPolynomialEqSum)
    obtain ⟨I, hI⟩ : ∃ I, PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ mvPolynomialEqSum).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, polynomialMvPolynomial C i₀ x ^ d * polynomialMvPolynomial C i x = a := fun i => by
      have f := subringGtMul (subringGtPow_2 (subringGt w i₀) d) (subringGt w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← adjoinEqA, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), RelAevalAllRelData.mvPolynomialIdentity_2 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((matrixEqCard_2 c hc ce cn (F := polynomialMvPolynomial C ∘ I) mvPolynomialEqSum
      (subringGtPow_2 (subringGt w i₀) d).1.1 fun _ => (subringGt w _).1.1).symm.trans ((pderivDivisibilityIdentity c (F' := fun l _ => a (I l)) (fun l => ha _)
        mvPolynomialEqSum).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := finrankIdentity c hc ce mvPolynomialEqSum
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.natDegreeNeEval_2 D.y₀)ᵀ * isKillingDistinct D.L ℂ * 1 = 0 := mvPolynomialIdentity_4 fun u v => by
      rw [← MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulIdentity_136, ← MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (isUnitDet_3 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [Dt.castGt, e2]
  refine ⟨θ, a1, i1Impl.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (AdelicGaloisAction.linExpSym C) (AdelicGaloisAction.linExpSym C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, lieLeNorm⟩ := C.inv _ _ _ _ m
  have c1 : AdelicGaloisAction.ExpSymMatrixCondition u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : AdelicGaloisAction.ExpSymMatrixCondition v := (C.wf _ _ _ _ m').2.2.2.1
  have := AdelicGaloisAction.mapMatrixEqMul (v := fun _ => 1) fun N p => AdelicGaloisAction.expSym_9 (lieLeNorm N p)
  rw [AdelicGaloisAction.mulEqSurjective, AdelicGaloisAction.submonoidDepCondition] at this
  obtain rfl : β = β' := AdelicGaloisAction.injectiveIdealSpan (by
    rw [← mul_one (AdelicGaloisAction.idealSpan_2 β), ← this, ← mul_assoc, ← (AdelicGaloisAction.idealSpanIff c1 c2).1 l, (AdelicGaloisAction.idealSpanIff c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, expSym_3⟩
  rw [kkImpl, kkImpl, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
