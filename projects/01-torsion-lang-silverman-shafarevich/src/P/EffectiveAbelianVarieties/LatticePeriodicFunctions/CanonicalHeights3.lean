import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.StarImSum
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.MulIdentity
import P.EffectiveAbelianVarieties.ComplexTori.SuccNsmulTwoStepInduction
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open ComplexTori.T ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization subgroupInProof_3 Matrix

theorem DiscreteTopologyOfIsOpenSingletonTheory.idealInProof_2 {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.existsValuationSubringAlgebraMap, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.imm z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem DiscreteTopologyOfIsOpenSingletonTheory.isUnitGtElim {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : subringMvPolynomial W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (ofRealIdentity v.1 ⬝ᵥ mapsToIdentity W v)) * r (mapsToIdentity W v))
    (R2Impl : ∀ l v, R (v + weierstrassPIdentity l) = ex ((4 : ℕ) ^ 2 * sym v (weierstrassPIdentity l)) * R v) : ∃ γ : toLexInProof (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ inlIdentity 4 W v := by
  obtain ⟨π, hπ⟩ := s.algebraMapEqAeval
  have q4Impl : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.isUnitGtElim (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : mapsToIdentity W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • mapsToIdentity W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : ofRealIdentity (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • ofRealIdentity a.1 := funext fun i => by simp [ofRealIdentity]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ q4Impl, R2Impl, ← mul_assoc, ← addEqMul, symIdentity, symIdentity, symIdentity_4 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, oneIdentity, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ q4Impl, Finset.sum_apply] at this
  exact this

theorem canonicalHeights_25 : CanonicalHeights.SubmoduleEncardCondition := by
  intro h e W c₀ ε θ minpolyIdentity T _ x τ ρ pts
  have s := minpolyIdentity.sg
  obtain ⟨H, hH, k⟩ := SubConjIsHermitianTheory.starEqMul s.1 s.2
  replace k (a b) : (relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, efImpl⟩ := StarDotProductStarTwoStepInductionTheory.differentiableAtGtTop s hH k
  obtain ⟨Λ, hΛ, t⟩ := addSubgroupIff_3 s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  have injectiveIdentity : ∀ z, ∃ a, mapsToIdentity W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (mapsToIdentity W a)) • periodPair 4 W (mapsToIdentity W a) =
      Complex.exp (Real.pi / 2 * relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W a)) • inlIdentity 4 W a := by
    rw [efImpl, SubConjIsHermitianTheory.expIdentity_5, s.inlIdentityEqPow, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (mapsToIdentity W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (addSubgroupInProof h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (mapsToIdentity W a) : V (Fin h)) : V (Fin h) ⧸ addSubgroupInProof h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : mapsToIdentity W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • periodPair 4 W z, ⟨⟨DiscreteTopologyOfIsOpenSingletonTheory.iffLinearIndependentSubmodule P Λ fun a => ?_,
    ⟨Fintype.card (toLexInProof (Fin h) 4), Λ, _, le_rfl, DiscreteTopologyOfIsOpenSingletonTheory.idealInProof_2 t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F natStarIdentityGt hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans RingAutSumUpdateOfMemTheory.addSubgroupIff_2
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := injectiveIdentity z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact pts.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := injectiveIdentity z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := StarDotProductStarTwoStepInductionTheory.addSubgroupIff_2 m
    obtain ⟨q, rfl⟩ := DiscreteTopologyOfIsOpenSingletonTheory.totalDegreeEqAeval n0 hl
    exact ⟨τ q, (hu _ _).2 (pts.tor q)⟩
  · obtain ⟨b, rfl⟩ := injectiveIdentity l
    obtain ⟨l', rfl⟩ := StarDotProductStarTwoStepInductionTheory.addSubgroupIff_2 ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := injectiveIdentity z
    beta_reduce
    rw [v a, ← addIdentity_23, v, s.inlIdentityEqSym (by decide), addIdentity_23, StarDotProductStarTwoStepInductionTheory.addIdentity_80, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity hH (mapsToIdentity W a) (mapsToIdentity W (weierstrassPIdentity l')),
      smul_smul, smul_smul, ex, SubConjIsHermitianTheory.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := injectiveIdentity z
    obtain ⟨c, hc⟩ := pts.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := injectiveIdentity z
    exact (pts.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := DiscreteTopologyOfIsOpenSingletonTheory.isUnitGtElim s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul natStarIdentityGt)
      (R := fun a => (Complex.exp (Real.pi / 2 * relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W a)))⁻¹ * F (mapsToIdentity W a))
      (fun a => by
        beta_reduce
        rw [efImpl, SubConjIsHermitianTheory.expIdentity_5]
        exact (DiscreteTopologyOfIsOpenSingletonTheory.mulIdentity_241 _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [addIdentity_23, hF _ ((hΛ _).2 (RingAutSumUpdateOfMemTheory.addSubgroupIff_2.2 ⟨l, rfl⟩)), StarDotProductStarTwoStepInductionTheory.addIdentity_80, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity hH (mapsToIdentity W a) (mapsToIdentity W (weierstrassPIdentity l))]
        exact DiscreteTopologyOfIsOpenSingletonTheory.vanishingIdealIff _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (SubConjIsHermitianTheory.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := injectiveIdentity z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end CanonicalHeights.P
