import P.MixedShimuraVarieties.JacobiForms.OfRealIdentity
import P.MixedShimuraVarieties.JacobiForms.ForAllDataCondition
import P.MumfordTateHeights.EffectiveLieBounds.Submodule

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (submoduleAddSubmonoid g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

def ValuationConditionSubgroupCondition_2 (H : LstSubgroupCondition) : Prop := ∀ g n M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (D : distLeAdd g (n + 1) M (subInProof_14 n)) (Γ : Subgroup (submoduleAddSubmonoid g)),
  ∀ h ∈ D.isHomogeneousIdentity, ∃ f ∈ fromRowsInProof Γ n, ∀ p ∈ aevalIdentity_23 g n, f p = 0 ↔ ∃ γ ∈ subgroupInProof_15 H Γ n, h (mvPolynomialPolynomial_3 (arithmeticActionDistBound γ p)) = 0

variable (H : LstSubgroupCondition) {γ : submoduleAddSubmonoid (g + (n + 1))} {p q : aevalIdentityFromCols g n}
include H
theorem subgroupIdentity_2 {r : ℕ} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {γ : submoduleAddSubmonoid (g + r)} (a : baseVarInProof γ) {Z : Set (Pt (g + r))} (hZImpl : Z ⊆ detEqUniv g r) :
    fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl γ.1 '' Z) = arithmeticActionImpl γ.1 '' fixedFieldMemIcc (subgroupInProof_5 g r M) Z := by
  obtain ⟨S, nm⟩ := submoduleInProof_8.fin
  have matrixInProof := fun δ h => ((submoduleInProof_8.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (baseVarInProof.fderivIdentity a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.addMemIsUnitNonsingInvIff (matrixInProof _ k) a (hZImpl hz), ← H.addMemIsUnitNonsingInvIff a (matrixInProof δ h) (hZImpl hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.addMemIsUnitNonsingInvIff a (matrixInProof _ k) (hZImpl hz), ← H.addMemIsUnitNonsingInvIff (matrixInProof δ h) a (hZImpl hz), inv_mul_cancel_right]

variable (generalPositionGt : SurjectiveDenSubgroupCondition)
include generalPositionGt
theorem valueEqZero_645 {f : aevalIdentityFromCols g n → ℂ} (hf : f ∈ fromRowsInProof Γ n) (a : γ ∈ subgroupInProof_15 H Γ n) (h : p ∈ aevalIdentity_23 g n) (z : f p = 0) :
    f (arithmeticActionDistBound γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := existsAevalIdentity_2 generalPositionGt h
  obtain ⟨γ₀, b, l, x, d⟩ := existsSingle H a
  rw [arithmeticActionIdentity_100 H d hτ]
  have e : ∀ α ∈ s, fIff m (u α) (arithmeticActionImpl γ₀.1 τ) (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * fIff m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, j1Impl, j2Impl, -⟩ := ((generalPositionGt g).2 Γ k m (u α)).1 (hu α hα)
      exact (j2Impl _ (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ l).trans (congrArg _ (j1Impl γ₀ b τ hτ v))
  simp only [fIff] at e z ⊢
  generalize (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : eeImpl (-(m * inrFIff (arithmeticActionImpl γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (eeImpl (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (derivationInProof γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * eeImpl (-(m * inrFIff τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (sizeInProof : LieIntegralBoundCondition) (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯) (D : distLeAdd g (n + 1) M (subInProof_14 n))
include sizeInProof submoduleInProof_8
theorem liftIdentity_7 {Y : Set (aevalIdentityFromCols g n)} (hY : Y ⊆ aevalIdentity_23 g n) : up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y =
    fixedFieldMemIcc (subgroupInProof_5 g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (subgroupIff H sizeInProof D (addEqP H generalPositionGt (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (addEqP H generalPositionGt (hY hp)).1
    have m' := H.aevalMemO ((submoduleInProof_8.mem δ).1 a).1 (addMembership_7 H m t)
    exact ⟨m', p, hp, (subgroupIff H sizeInProof D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem addEqArithmeticAction (a : γ ∈ subgroupInProof_15 H Γ n) {Y : Set (aevalIdentityFromCols g n)} (hY : Y ⊆ aevalIdentity_23 g n) :
    up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (arithmeticActionDistBound γ '' Y) = arithmeticActionImpl γ.1 '' up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y := by
  rw [liftIdentity_7 H generalPositionGt sizeInProof submoduleInProof_8 D hY, liftIdentity_7 H generalPositionGt sizeInProof submoduleInProof_8 D (by rintro _ ⟨p, hp, rfl⟩; exact (aevalIdentityEqArithmeticAction H generalPositionGt a (hY hp)).1),
    ← subgroupIdentity_2 H submoduleInProof_8 a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact addMembership_7 H (addEqP H generalPositionGt (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, mvPolynomialPolynomial_3 (arithmeticActionDistBound γ p) + ofRealIdentity_6 g n t = arithmeticActionImpl γ.1 (mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n (u + t)) := fun p hp => by
    have m := (addEqP H generalPositionGt (hY hp)).1
    exact (aevalIdentityEqArithmeticAction H generalPositionGt a (hY hp)).2.imp fun u e t => by rw [e, ← arithmeticActionIdentity_72 H a.1.1 (addMembership_7 H m u), addIdentity_314 H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem qIdentity_22 (b1Impl : B1Impl) (hΓ : ∀ γ₀ : submoduleAddSubmonoid g, CoreCondition (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ aevalIdentity_23 g n) (hq : q ∈ aevalIdentity_23 g n)
    (h : IdealIndRenameBindData (D.θ (mvPolynomialPolynomial_3 p)) (D.θ (mvPolynomialPolynomial_3 q))) : ∃ γ ∈ subgroupInProof_15 H Γ n, q = arithmeticActionDistBound γ p := by
  obtain ⟨δ, a, t, e⟩ := (subgroupIff H sizeInProof D (addEqP H generalPositionGt hp).1 (addEqP H generalPositionGt hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := existsAevalIdentity_2 generalPositionGt hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := existsAevalIdentity_2 generalPositionGt hq
  obtain ⟨matrixInProof, pr⟩ := (submoduleInProof_8.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring matrixInProof
  rw [inrFIffIdentity, inrFIffIdentity, ofRealIdentity_6, ← H.addIdentity_49 hτ _ (singleIsSymm y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.zModIff hτ (comapIffValuation n v) (singleIsSymm y (inrFIff τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (submoduleInProof_8.off _ (H.zModIff hτ' (comapIffValuation n v') (singleIsSymm y' (inrFIff τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← singleIdentity_68 H b1Impl hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, singleIdentity_68 H b1Impl hτ v hy, smul_mul_assoc])
  rw [H.mulMembershipEqToR hτ _ (singleIsSymm y' _) d] at e
  have subIsSymm := (singleIsSymm y' (inrFIff τ v + t)).add (matrixIsSymm_3 (H.isSymmInProof_5 (derivationInProof γ₀.1) (matrixInProof_81 b) d.subIsSymm (comapIffValuation n v)))
  have e1 := congrArg rankLeMinpoly e
  have e2 := congrArg morGt e
  rw [H.subIsSymmEq hτ' _ (singleIsSymm y' _), H.subIsSymmEq (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ subIsSymm] at e1
  rw [H.morGtEqV hτ' _ (singleIsSymm y' _), H.morGtEqV (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ subIsSymm, mulIdentity_174] at e2
  obtain ⟨γ, u, w⟩ := existsSingle_2 (n := n) H (hΓ γ₀ (H.coeffMembershipEqToBlocks d ▸ (submoduleInProof_8.idealIdentity_2 δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [arithmeticActionIdentity_100 H w hτ, e1, show v' = toR (derivationInProof γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [comapIffValuation, matrixInProof_4, matrixInProof_81] using congrFun (congrFun e2 i) 0]

omit submoduleInProof_8 in
theorem inlInrDepGt (pairIdentity : CoefficientNormConjData) (modelInProof_3 : SubDerivationCondition) (tr : BijOnClosedCondition) (b1Impl : B1Impl) (go : SubMembershipValuationCondition) (hb : MBImpl) (mu' : SubIsSymmCondition_2) (fderivGt : SubringMonomialIsOfFinAdCondition) (al : SubringSpecCondition)
    (subringInProof_18 : ValuationConditionDifferentiableOn) (filterPairIdentity : ValuationConditionAevalIdentity) (f2 : ValuationConditionSubgroupCondition_2 H) : ForAllDataCondition_2 := by
  rintro z g n Γ ⟨N, inlInr_2, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).depGt (mu' g)).depGt (al g)).depGt (z g)
  have natDegreeBound : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ inlInr_2) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (subInProof_14 n) isSymmInProof_7
  have submoduleInProof_8 := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, zilberPinkConjectureEqToL⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, gLePow⟩ := filterPairIdentity g n M c 𝒯 G D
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
  refine fin pairIdentity.submoduleMatrix_13 pairIdentity.submoduleMatrix_71 pairIdentity.subgroupInProof_21 pairIdentity.conjInProof_32 tr (a := arithmeticActionDistBound) (Γ := subgroupInProof_15 H Γ n) (σ := mvPolynomialPolynomial_3) (θ := D.θ)
    (pairIdentity.coeffX_2 _ _ _ _ _ D.model).1 (pairIdentity.subIff_5 _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    smImpl ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [arithmeticActionDistBound, colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl, (addEqP H generalPositionGt a).2], fun γ b => ⟨(aevalIdentityEqArithmeticAction H generalPositionGt b a).1,
      fun δ d => mulIdentity_419 H generalPositionGt b d a⟩⟩) (fun p a q => subgroupIff_2 H generalPositionGt a) (fun γ a W cl => ?_) ?_ starIdentity_2
    (fun f hf => ⟨closedIdentity_7 H pairIdentity.conjInProof_15 sizeInProof b1Impl subringInProof_18 fderivGt generalPositionGt G submoduleInProof_8 D inlInr_2 hN natDegreeBound hf, fun γ a p b => valueEqZero_645 H generalPositionGt hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ aevalIdentity_23 g n ∧ D.subMembershipSubalgebra (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := zilberPinkConjectureEqToL 𝔥 T v1 v2
    rw [show Module.finrank ℚ (subInProof_14 n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, gLePow, ← v3] at this
    exact Nat.succ_injective this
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
