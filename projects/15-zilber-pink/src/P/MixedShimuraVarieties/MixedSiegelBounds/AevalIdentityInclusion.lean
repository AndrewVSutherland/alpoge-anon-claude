import P.MixedShimuraVarieties.JacobiForms.PairIdentitySubmoduleMatrix
import P.MixedShimuraVarieties.MixedSiegelBounds.ClosedIsLeastCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial MixedSiegelBounds.BaseSubalgebraCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aevalIdentityInclusion (H : LstSubgroupCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) (sizeInProof : LieIntegralBoundCondition) (pairIdentity : CoefficientNormConjData) (modelInProof_3 : SubDerivationCondition) (tr : BijOnClosedCondition) (b1Impl : B1Impl) (hb : MBImpl) (fderivGt : SubringMonomialIsOfFinAdCondition) (subringInProof_18 : ValuationConditionDifferentiableOn)
    (filterPairIdentity : ValuationConditionAevalIdentity) (f2 : ValuationConditionSubgroupCondition_2 H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (G : ValuationCondition g M c 𝒯) (inlInr_2 : 0 < N)
    (natDegreeBound : N ∣ M) (D : distLeAdd g (n + 1) M (subInProof_14 n))
    (sp : F.Spec (detEqUniv g (n + 1)) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (submoduleAddSubmonoid g)}
    (hN : ∀ γ : submoduleAddSubmonoid g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : ClosedIsLeastCondition (aevalIdentity_23 g n) (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 D.subMembershipSubalgebra
      (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) (ArithmeticActionDenSubgroupCondition Γ) {Y | Y ⊆ aevalIdentity_23 g n ∧ D.subMembershipSubalgebra (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y)} := by
  have submoduleInProof_8 := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := filterPairIdentity g n M c 𝒯 G D
  have smImpl := fun p (h : p ∈ aevalIdentity_23 g n) => (addEqP H generalPositionGt h).1
  have starIdentity_2 := fun p (a : p ∈ aevalIdentity_23 g n) q (b : q ∈ aevalIdentity_23 g n) =>
    qIdentity_22 (Γ := Γ) H generalPositionGt sizeInProof submoduleInProof_8 D b1Impl (fun γ₀ h => hN γ₀ (colIdentityMemValuationSubring.coreCondition (natDegreeBound.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ aevalIdentity_23 g n, ∀ Y' ⊆ aevalIdentity_23 g n, up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y = up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y' →
      isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ) Y ⊆ isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (subgroupIff_2 H generalPositionGt (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨smImpl p (a hp), p, hp, oneNeZeroOneSmul _⟩
    obtain ⟨δ, y, rfl⟩ := starIdentity_2 p' (b hp') p (a hp) k
    exact ⟨p', hp', (subgroupIff_2 H generalPositionGt (b hp')).2 ⟨_, mul_mem x y, (mulIdentity_419 H generalPositionGt y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, existsMvPolynomialIdeal 𝔥 B v₀ L w₀ ⊆ aevalIdentity_23 g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine topIdentity_21 pairIdentity.submoduleMatrix_13 pairIdentity.subgroupInProof_21 tr (R := ArithmeticActionDenSubgroupCondition Γ) (a := arithmeticActionDistBound) (Γ := subgroupInProof_15 H Γ n) (σ := mvPolynomialPolynomial_3) (θ := D.θ)
    (pairIdentity.coeffX_2 _ _ _ _ _ D.model).1 (pairIdentity.subIff_5 _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    smImpl ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [arithmeticActionDistBound, colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl, (addEqP H generalPositionGt a).2], fun γ b => ⟨(aevalIdentityEqArithmeticAction H generalPositionGt b a).1,
      fun δ d => mulIdentity_419 H generalPositionGt b d a⟩⟩) (fun p a q => subgroupIff_2 H generalPositionGt a) (fun γ a W cl => ?_) ?_ starIdentity_2
    (fun f hf => ⟨closedIdentity_7 H pairIdentity.conjInProof_15 sizeInProof b1Impl subringInProof_18 fderivGt generalPositionGt G submoduleInProof_8 D inlInr_2 hN natDegreeBound hf, fun γ a p b => valueEqZero_645 H generalPositionGt hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ aevalIdentity_23 g n ∧ D.subMembershipSubalgebra (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity {T ∈ detEqUniv g (n + 1) | arithmeticActionImpl γ.1 T ∈ W} :=
      closedInProof_2 (fun _ h => h.1) fun T t oneLtValuation => by
        obtain ⟨f', x, y, w⟩ := valueNeZero_41 cl (H.aevalMemO a.1.1 t) fun c => oneLtValuation ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((fderivGt g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert transitionMapImpl smImpl k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := aevalIdentityEqArithmeticAction H generalPositionGt a hp
    have m := H.aevalMemO a.1.1 (smImpl p hp)
    exact (ackMembershipMembership cl m (smImpl _ x) ((subgroupIff H sizeInProof D m (smImpl _ x)).2 ⟨1, one_mem _, t, by
      rw [colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl, e, arithmeticActionIdentity_72 H a.1.1 (smImpl p hp)]⟩)).trans (and_iff_right (smImpl p hp)).symm
  · obtain ⟨S, nm⟩ := submoduleInProof_8.fin
    obtain ⟨S', x, y⟩ := mulMembership_10 (Γ := subgroupInProof_15 H Γ n) (Γ₁ := subgroupInProof_5 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := aevalIdentityEqArithmeticAction H generalPositionGt (mul_mem (inv_mem h.2.1) a) hp
    exact (subgroupIff H sizeInProof D (smImpl p hp) (smImpl _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (aevalIdentityEqArithmeticAction H generalPositionGt x (hY hp)).1, ?_⟩⟩
    have natDegreeEqEval := ((H.prodEqMul g _).2.2.1 γ x.1.1).1
    obtain ⟨lieComap, j⟩ := PolynomialBounds.existsExistsDerivationIsUnitNonsing (PolynomialBounds.isUnitDet_6 natDegreeEqEval) 𝔨
    obtain ⟨-, k1Impl, -, k2Impl⟩ := modelInProof_3 g _ _ natDegreeEqEval
    obtain ⟨-, k3, k4, -⟩ := (k2Impl 𝔨 lieComap j).2.2 T' a.1
    refine ⟨lieComap, _, k3 a, (PolynomialBounds.iffDerivationMatrix (PolynomialBounds.isUnitDet_6 natDegreeEqEval) (k1Impl _) j).1 b, ?_⟩
    rw [addEqArithmeticAction H generalPositionGt sizeInProof submoduleInProof_8 D x hY, e, ← subgroupIdentity_2 H submoduleInProof_8 x.1.1 fun _ h => h.1, ← k4,
      show arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) from funext (arithmeticActionIdentity_9 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨existsMvPolynomialIdeal 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := closedMem smImpl (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end OptimalSubvarieties.JacobiForms
