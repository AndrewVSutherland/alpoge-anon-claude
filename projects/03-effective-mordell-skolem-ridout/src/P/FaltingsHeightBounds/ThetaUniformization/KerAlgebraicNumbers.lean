import P.FaltingsHeightBounds.ThetaUniformization.FoundationsLemmas
import P.FaltingsHeightBounds.ThetaUniformization.InjInjectiveEq
import P.FaltingsHeightBounds.ThetaUniformization.XIdentityIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization ThetaConstants ThetaConstants.repEqZero Matrix Filter Topology Arithmetic.AbelianHeights AlgebraicGeometry

theorem kerAlgebraicNumbers : IntermediateFieldAlgebraicClosure_9 := by
  intro M hM h8Impl K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy mulEqIsOfFinOrder c
  obtain ⟨e, he⟩ : ∃ e : AlgebraicNumbers →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L AlgebraicNumbers := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L AlgebraicNumbers := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K AlgebraicNumbers) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : OpensSurjSurjectiveData (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : subringMvPolynomial Ω := s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  let j : V (Fin A.dim) →+ EncArrTopEncData B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ mapsToIdentity Ω a) := by rw [← hP]; rfl
  have principal (l) : j (weierstrassPIdentity l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, inlEqFromCols Ω (Sum.elim l.1 l.2)⟩)
  have tr : subringInProof_7 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← inlEqFromCols, ← hP] at q
    exact addSubgroupIff.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (addSubgroupIff.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := valueNeZero_85 s (arithmeticAbelianHeights_5 hM)
  have diff := differentiableGt (M := M) s
  obtain ⟨n, a, O, f, valuationSubringRatFunc_4, h⟩ := xIdentityIdentity_3 x i ((diff c).comp T.symm.differentiable)
    ((diff (arithmeticAbelianHeights_5 hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = arithmeticAbelianHeights_5 hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((expInProof_2 M Ω · (arithmeticAbelianHeights_5 hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : cjImpl B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := existsIsAlgClosureAlgebraicNumbers e hσ
        obtain ⟨Q, rfl⟩ := pIdentity_3 (isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl (by positivity) o
        exact ((subgroupRingAut.hIdentity_2 rfl _ _ (algebraMapIdentity_24 hσ) Q).trans (subgroupRingAut.hIdentity_2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from mulEqIsOfFinOrder (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (injectiveInProof_3 B e rfl (((Pt.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := existsRightNeZeroOfMulPosOfNeZero g₀ s hM.ne' (.trans (by decide) h8Impl) hy
      obtain ⟨phase, k⟩ := injInjectiveEq_2 tr principal hM.ne' h8Impl (morSubgroupEq g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (h8Impl.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (AllData.Pt.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, infinitePlaceInProof, hκ⟩ := dNeValuationIdentity (M := M) s ((M : ℝ) • b)
      have v (c) : expInProof_2 M Ω z c = κ * phaseInProof_2 c * inlIdentity M Ω b c := by
        rw [ThetaCharacteristics.K.inlIdentity, ← valuationIdentityEqIntermediate s, ← hκ, smulFstSmulSndEq, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (addSubgroupInProof_9 s (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) hM.ne').2
        (mapsToIdentity Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.inlIdentityEqPow, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ infinitePlaceInProof, mul_left_comm (phaseInProof_2 _), mul_div_mul_left _ _ (SpanBoundArithmeticActionCondition.valueNeZero _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (Pt.xIdentity_2 (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ Pt.xIdentity_2 (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, valuationSubringRatFunc_4, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.differentiableAtGtTop O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) ≠ 0 := by
      by_contra! q
      exact ne ((ExistsMemFrontierIsMaxOnNormSphereTheory.prodLeNorm isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((topLeXIdentity x (valuationSubringRatFunc_4.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (arithmeticAbelianHeights_5 hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [expInProof_59, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end ExplicitAbelianVarieties
