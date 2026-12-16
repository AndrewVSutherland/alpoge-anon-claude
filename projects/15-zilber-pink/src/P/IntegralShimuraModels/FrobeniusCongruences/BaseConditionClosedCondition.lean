import P.PureShimuraVarieties.ShimuraDatumOperations.TrivToContinuousLinearMap
set_option autoImplicit false
noncomputable section
namespace PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps PureShimura.MonodromyFramework PureShimura.L NormedSpace
def BaseConditionClosedCondition : Prop := BaseCondition fun D M _ _ θ => ∀ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W →
  ∃ (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (U : CoeffConstantZeroCondition D.n), B ⊆ W ∧ h ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ fixedFieldMemIcc (D.subMembership M) B) ∧ D.MvPolynomialEvalCondition_6 B ∧
    (∀ y ∈ B, D.valuationPrimes U y ∧ B ⊆ D.submoduleSubmodule U y ∧ ∀ f, D.OpensDifferentiableAtToMulData f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.subMembership M, ∃ 𝓡 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, arithmeticAction γ y ∈ B) ∧ N.AddEqOfEqSubTransposePowTheory.ElimSubmonoidCondition 𝓡 comapIdentity ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (arithmeticAction γ x) = 0) → ∀ y ∈ B, ∀ z ∈ submoduleInProof_2 U, ∀ γ ∈ Γ,
        F (arithmeticAction γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem subringMatrix_10 (u1 : U1Impl) (primrecGtUnpair : U2Impl) (key : hImageDisjoint) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (subringInProof_26 : BasisDifferentiableCondition) (minpolyIdentity : CharZeroCardCondition) (pairIdentity_2 : MvPolynomialElimCardCondition) (coreInProof_9 : MonodromyFramework.AddSubgroupCardCondition) (coreInProof_38 : MonodromyFramework.MvPolynomialSubgroupCondition_15)
    (subringCondition : MonodromyFramework.IdealMvPolynomialCondition_16) (mon : MonodromyFramework.SubmoduleCondition_7) (ub : UniformBoundsImpl) : BaseConditionClosedCondition := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := subringInProof_26 D
  obtain ⟨a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨y1Impl, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne y1Impl (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, s3Impl⟩ := valueEqZero_7 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, mvPowerSeriesPderiv, hx, sep, -⟩ := ub D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := pairIdentity_2 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, hZImpl, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨y1Impl, hy1, s3Impl⟩
  have hxp : ∀ v, U.x v = elimCard_2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have hSymIdentity : ∀ y ∈ elimCard_4 D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = elimCard_2 θ c₀ 𝒰 y := fun y h =>
    ⟨mvPowerSeriesPderiv ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, submoduleZMod_126⟩ := subringCondition _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hZImpl hz
    exact ⟨_, (hSymIdentity y hy).1, (hSymIdentity y hy).2⟩
  have hO := fun p hp => mvPowerSeriesPderiv.subset (hS p hp).1.2.1
  have ac := fun (γ : D.subMembership M) p hp => (congrArg c.pt (submoduleIdentity_12 γ (hO p hp).1)).trans (integrableGt.mvPolynomialEqAeval γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt _ _ _ S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := subgroupZMod_3 D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt
  obtain ⟨Φ, hΦ, mvPowerSeriesConstantCoeff_4⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at mvPowerSeriesConstantCoeff_4
  have hBMemW : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have analyticAtGtPolynomial := fun f hf p hp => ((differentiableAtGtTop f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have addBound : ∀ γ x, cardIdentity_2 (R.ρ γ) *ᵥ x = arithmeticAction γ.1 x := fun γ x => congrArg (cardIdentity_2 · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.valuationPrimesMulVecLin y hy).1, (hV.valuationPrimesMulVecLin y hy).2, fun f hf z => ?_⟩, Γ.map (D.subMembership M).subtype,
    Subgroup.map_subtype_le _, vanishingIdealIff R, ?_, algebraMapIdentity u1 primrecGtUnpair D.mem (fun γ => r1 γ ▸ idealIdentityIdentity_3 (AlgImpl.canonicalHeightsMulNonneg γ.2))
      fun w => ⟨_, (r2 w).trans (matrixMapSmulEq _ _).symm⟩, fun F hF x z => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hBMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hBMemW p hp, (mvPowerSeriesConstantCoeff_4 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (mvPowerSeriesConstantCoeff_4 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := submoduleZMod_126 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (hSymIdentity y h3).1 (hpx.trans (hSymIdentity y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact coreInProof_38 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨analyticAtGtPolynomial f hf p hp, analyticAtGtPolynomial f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, tendstoGtAtTop, 𝓑, -, b1Impl, b2Impl⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := b2Impl p hp (mem_ball_self tendstoGtAtTop)
    have m := (b1Impl σ hσ).2 _ (mem_ball_self tendstoGtAtTop)
    have t := ((b1Impl σ hσ).1 _ (mem_ball_self tendstoGtAtTop)).continuousAt
    have t1 := (((exactsSubmoduleIdentity _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 tendstoGtAtTop) fun w hw => hcov.intermediateFieldAlgebraicNumbers γ hγ _ ((b1Impl σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (inrIdentity γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.analyticAtGtPolynomial.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (coreInProof_9 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (analyticAtGtPolynomial f hf p hp).restrictScalars) ⟨p.1, fun w => inrIdentity γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.intermediateFieldAlgebraicNumbers δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (addBound δ _)).symm.trans (cardIdentityEqZero key hcov hconn hF (fun γ m => addBound γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (wMembership (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (matrixInProof_14 D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (algebraMapIffMul (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => injectiveLieAlgebra D.mem (by
    rw [mulIdentity_3, h2, sum_mulVec, sumIdentity_2]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, matrixMapSmulEq, sub_mulVec, one_mulVec, subIdentity, show algebraMapIffMul (γ j) = idealIdentity ℚ (γ j) from rfl,
        idealIdentityIdentity_5 (AlgImpl.canonicalHeightsMulNonneg (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [mulVecDotProductEq, matrixIdentity_12, e, show matrixInProof_4 (∑ j, t j • (algebraMapIffMul (γ j) - 1)) = ∑ j, (t j : ℝ) • (idealIdentity ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [matrixInProof_4, algebraMapIffMul, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.intermediateFieldAlgebraicNumbers β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem arithmeticActionOneMulVec (ch : N.EqvSymCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (al : CharZeroFamCondition) (fkImpl : F.IsCompactRelBoundCondition) (fpImpl : BaseConditionClosedCondition) : BaseConditionMvPolynomialCondition := fun D M κ _ θ 𝒯 M0 M3Impl hB => by
  have a1 : ∀ x : MatrixMvPolynomialCondition D.n ℝ, arithmeticAction 1 x = x := fun x => (congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.SubSubmoduleCondition ⊤ D.y₀ := ⟨AlgImpl.memConnectedComponentInMemMem, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
    have hW := (al D M _ θ 𝒯 M0 M3Impl hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, idealSpan, k⟩ := fpImpl D M _ θ 𝒯 M0 M3Impl hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 M3Impl hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, h6Impl⟩ := (fkImpl D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.submoduleSubmodule U y := by
      have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => h6Impl ⟨m, yMemSubmodule⟩)
      rwa [(AlgImpl.canonicalHeightsMulNonneg (inv_mem hγ)).2, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this
    obtain ⟨F, hF, e⟩ := ackBound ch idealSpan P
    obtain ⟨z₁, i1Impl, e1⟩ := xEqExp dimInProof_3 t.1 (h7 hx)
    obtain ⟨z₂, i2Impl, e2⟩ := xEqExp dimInProof_3 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (AlgImpl.arithmeticActionMembership (AlgImpl.canonicalHeightsMulNonneg (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem i1Impl))
      y hy _ i2Impl 1 (one_mem _)
    rw [a1, e1, mulVec_neg, matrixMapNegEq, mulVec_mulVec y, mul_eq_one_comm.1 (expEqOne_4 _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, Γ, -, 𝓡, st, idealSpan, k⟩ := fpImpl D M _ θ 𝒯 M0 M3Impl hB _ hW
  refine ⟨B, h, U, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, fun y hy => ⟨(phiInProof y hy).1, (phiInProof y hy).2.1, (phiInProof y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := ackBound ch idealSpan P
  obtain ⟨w, i, e1⟩ := xEqExp dimInProof_3 (phiInProof y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((phiInProof y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory
