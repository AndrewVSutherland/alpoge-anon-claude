import P.MumfordTateHeights.EffectiveLieBounds.PolyMemOfEqOfMem
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mulMembershipIdentity_8 (prodEqMul : CharZeroSymplecticGroupCondition) (b : subringInProof_9 g r ℚ) (s : subalgebraInProof_3 r ℚ) : (mulMembership 1 b s)⁻¹ = mulMembership 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    reindexIdentity, map_neg, valueEqZero_72, neg_zero, smul_zero, add_zero]
  exact ((prodEqMul g r).1 ℚ).2.1)
theorem mulMembershipIdentity_7 (prodEqMul : CharZeroSymplecticGroupCondition) (b : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm) :
    mulMembership 1 b s * submatrixIdentity_2 g r * (mulMembership 1 b s)⁻¹ = analyticAtIdentity 1 0 b ((2 : ℚ) • s) := by
  rw [submatrixIdentity_2, mulMembershipEqAdd_2 prodEqMul (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, valueEqZero_73, mul_one]
theorem injectivePolynomial (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (b : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ}
    (hs : s.IsSymm) : rankLeMinpoly (castToBlocks (mulMembership 1 b s) T) = rankLeMinpoly T ∧ morGt (castToBlocks (mulMembership 1 b s) T) = morGt T + matrixInProof_4 b ∧
      ssImpl (castToBlocks (mulMembership 1 b s) T) = ssImpl T + matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T)) := by
  obtain ⟨a1, a2, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have a3 := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) (ssImpl T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show mvPolynomialEqAeval _ _ _ = T from a1, ((l2Impl g).2.2.1 _).1, show toR (1 : matrixSymplecticGroup g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have a4Impl := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T + matrixInProof_4 b) _ (a2.add (((hs.map Rat.cast).add ((isSymmInProof_2 (matrixInProof_4 b) (morGt T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨a4Impl.1, a4Impl.2.1, a4Impl.2.2.1⟩
theorem mulMembership_29 (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof_3 : SubDerivationCondition) {𝔨 𝔩 : Lie (g + r)} {b : subringInProof_9 g r ℚ} {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm)
    (c : numberFieldHeight (mulMembership 1 b s) 𝔨 𝔩) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    (SubSubmoduleCondition 𝔩 T → SubSubmoduleCondition 𝔨 (castToBlocks (mulMembership 1 (-b) (-s)) T)) ∧ (IntegralIdentityLogCondition 𝔩 T → IntegralIdentityLogCondition 𝔨 (castToBlocks (mulMembership 1 (-b) (-s)) T)) :=
  have h := ((modelInProof_3 g r _ (mulMembership_2 prodEqMul (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (mulMembershipIdentity_8 prodEqMul b s ▸ derivationInProof_5 (isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem derivationEqMulMembership (prodEqMul : CharZeroSymplecticGroupCondition) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : ∃ (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℚ) (s : subalgebraInProof_3 r ℚ),
    derivationInProof γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (prodEqMul g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 h1
  obtain rfl : derivationInProof γ₀.1 = γ' := by
    rw [← (((prodEqMul g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem matrixEqAevalIdentity_2 (x y : subringInProof_9 g r ℤ) : matrixInProof_323 ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = bkImpl (aevalIdentity_14 ℚ x) (aevalIdentity_14 ℚ y) := by
  rw [map_sub, bkImpl, ← aevalIdentityIdentity_22 ℚ]
  exact congrArg₂ _ ((aevalIdentityIdentity_30 ℚ _ _).trans (congrArg (· * _) (aevalIdentityIdentity_30 ℚ _ _)))
    ((aevalIdentityIdentity_30 ℚ _ _).trans (congrArg (· * _) (aevalIdentityIdentity_30 ℚ _ _)))
theorem cardAbsSub {x y : subringInProof_9 g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |bkImpl x y i j| ≤ 2 * (Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (X * Y))) := by
  have hJImpl : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← aevalIdentityIdentity_22 ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast oneApplyAevalIdentityLe i j
  exact (abs_sub _ _).trans ((add_le_add (mulLeCard_10 (mulLeCard_10 (A := yᵀ) (fun i j => h' j i) hJImpl) h i j)
    (mulLeCard_10 (mulLeCard_10 (A := xᵀ) (fun i j => h j i) hJImpl) h' i j)).trans_eq (by ring))

theorem first (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : submoduleAddSubmonoid (g + r)) N, baseVarInProof γ → numberFieldHeight (derivationInProof γ.1) 𝔥 𝔪 → SubmoduleSpanCondition 𝔪.toSubmodule N → IntegralIdentityLogCondition 𝔥 T →
      ∃ (z : ℤ) (v : subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ analyticAtIdentity (z : ℚ) 0 (aevalIdentity_14 ℚ v) (aevalIdentity_14 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := existsPoly (submoduleInProof_105 (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (polyCardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ cjImpl hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(bIdentity_2 _ 0 _ 0 (aevalIdentity_14 ℚ 0) 0 (aevalIdentity_14 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixInProof_323 ℚ).map_zero, (matrixInProof_323 ℚ).map_zero⟩, subringEqZero m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := derivationEqMulMembership prodEqMul hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := lieInProof_5 g r T hA.1
  have q1Impl := mulMembership_2 prodEqMul (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 q1Impl) 𝔥
  obtain ⟨v, S, h3, -⟩ := pNeNatDegree_2 m1 prodEqMul (one_mem _) v₀ h1 hA.2.1 c1 (((sizeInProof g r).2.2 _ ((modelInProof g r T hA.1).2.2.2 _ q1Impl).1).2.1 𝔨
    ((((modelInProof_3 g r _ q1Impl).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, cjImpl, e, mulMembershipEqAdd_2 prodEqMul h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (cardFactorial_8 hm)) (entryLinearMap ℚ ℚ (e3Impl g r (.inr (.inr ⟨0, hr⟩))) (e3Impl g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v, S, b1Impl, b2Impl, -⟩ := pNeNatDegree_2 m1 prodEqMul h0 b hs hA.2.1 (e ▸ cjImpl) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at b1Impl b2Impl
      rw [← e, e1, mulEqOne_9, derivationInProof, derivationInProof, ← aevalIdentityIdentity_30, ← aevalIdentityIdentity_30] at b2Impl
      have t1 := (inrEqC t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, submoduleZMod_9 ℤ (γ⁻¹.1 * B * γ.1), placeValuationIdentity ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (submoduleZModEqV t 0 v S).symm.trans (congrArg (submoduleZMod_9 ℚ) b2Impl), (sIdentity_32 t 0 v S).symm.trans (congrArg (placeValuationIdentity ℚ) b2Impl)] at b1Impl
      exact b1Impl) _ ⟨h3, (submoduleIff_31 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((inrEqC _ _ _ _ _).symm.trans h4)

theorem existsBaseVarDerivation {𝔩 : Lie (g + r)} {N : ℕ} (l2Impl : TendstoFilterCondition) (h : TotalDegreeCondition 𝔩 N) :
    ∃ γ 𝔪, baseVarInProof γ ∧ numberFieldHeight (derivationInProof γ.1) 𝔩 𝔪 ∧ SubmoduleSpanCondition 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((l2Impl _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := existsExistsDerivationIsUnitNonsing hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← mulEqA hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (lieInProof_12 (derivationInProof γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (mulEqOne_9 γ).symm)⟩

theorem mvPolynomialIdentity_20 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (s4Impl : mvPolynomialInProof_18) (cardGt : NumberFieldFinrankCondition_7) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) : submoduleFrame_5 := by
  intro g r c hc
  obtain ⟨fpImpl, pp, hp⟩ := evalEqUniv_2 l1 l2Impl addBound_3 s1 s3Impl s4Impl cardGt m1 prodEqMul lieInProof_5 g r hc
  obtain ⟨f1, pf1Impl, hf1⟩ := first m1 prodEqMul modelInProof sizeInProof modelInProof_3 lieInProof_5 g r
  obtain ⟨𝔭, hp1, hp2⟩ := (sizeInProof g r).2.1
  obtain ⟨fn, existsIsUnitFactorial_2, hn⟩ := existsPolyLieSubalgebra (idealMvPowerSeries_2 (g + r))
  obtain ⟨singleMembership, pi, hi⟩ := existsPoly 𝔭.toSubmodule
  have P0 := Poly.idImpl.add (pi.comp existsIsUnitFactorial_2)
  have colIdentityMemValuationSubring := (Poly.const (Fintype.card (idealMvPowerSeries_2 g × Fin r))).mul ((polyCardFactorial (idealMvPowerSeries_2 g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomialImpl := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((polyCardFactorial (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (idealMvPowerSeries_2 g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((pf1Impl.comp P0).pow 2)).mul ((((Poly.const 1).add colIdentityMemValuationSubring).add BinaryPolynomialImpl).add
    (n0.mul (n0.mul (((Poly.const 1).add colIdentityMemValuationSubring).mul colIdentityMemValuationSubring))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, cjImpl, hm⟩ := existsBaseVarDerivation l2Impl hS
  have hQDistinct := ((prodEqMul g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := derivationEqMulMembership prodEqMul hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → numberFieldHeight (mulMembership 1 b s) 𝔨 𝔥 → numberFieldHeight (derivationInProof γ.1) 𝔥 𝔫 → SubmoduleSpanCondition 𝔫.toSubmodule M →
      SubSubmoduleCondition 𝔥 T → submatrixIdentity_2 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((isSymmInProof_2 b₀ (derivationInProof γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := aInProof_3 c1 c2
      rwa [eγ, (((prodEqMul g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((mulMembership_29 prodEqMul modelInProof_3 hs c1 hT.1).1 h2)
      ((injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ : ∃ 𝔥 𝔫, numberFieldHeight (derivationInProof γ.1) 𝔥 𝔫 ∧ SubmoduleSpanCondition 𝔫.toSubmodule (N + singleMembership (fn N)) ∧ IntegralIdentityLogCondition 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (IntegralIdentityLogCondition 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : IntegralIdentityLogCondition 𝔩 T
    · exact ⟨𝔩, 𝔪, cjImpl, wordInProof hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, a4Impl, -⟩ := (sizeInProof g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizerInProof_2 (isUnitDet_6 hQDistinct) cjImpl A) ?_,
      wordInProof (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((a4Impl 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, c3Impl⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 hQDistinct) 𝔭
    obtain ⟨lieComap, ofNatCond⟩ := existsDerivation (isUnitDet_6 hQDistinct) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((modelInProof_3 g r _ hQDistinct).2.2.2 _ _ c3Impl).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((c3Impl A).1 h)),
      fun h => (hp1 _).2 (((((modelInProof_3 g r _ (modelInProof_3 g r _ hQDistinct).1).2.2.2 _ _ (derivationInProof_5 (isUnitDet_6 hQDistinct) ofNatCond)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((ofNatCond A).2 h))⟩
  obtain ⟨z, v, S, z0, z1Impl, z2Impl⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have powMemAddSubmonoid : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • aevalIdentity_14 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, mvPolynomialSubring⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • aevalIdentity_14 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := mvPolynomialSubring ▸ ((isSymmInProof_4 m1 (g2.2.1 _ z2Impl)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := existsDerivation (isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) v0 hs0)) 𝔥
  have w1Impl : submatrixIdentity_2 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ z2Impl
    rw [mulIdentity_42 _ _ _ _ _ m1, inv_mul_cancel₀ powMemAddSubmonoid, smul_zero] at this
    rwa [c1, mulMembershipIdentity_7 prodEqMul v0 hs0, ev, mvPolynomialSubring, smul_inv_smul₀ two_ne_zero]
  have A1 := (mulMembership_29 prodEqMul modelInProof_3 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := lieInProof_5 g r _ A1.1
  obtain ⟨t1, -, t3Impl, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w1Impl)
  obtain ⟨-, u1, primrecGtUnpair⟩ := (a2 _ _ _ t1).1.1 (t3Impl w1Impl ▸ A1 :)
  obtain ⟨-, uniformBounds_9, spanBound_4⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((sizeInProof g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w1Impl)
  rw [(injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 _ hs0.neg).2.1] at u1
  rw [(injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 _ hs0.neg).2.2] at primrecGtUnpair
  obtain ⟨b, b1Impl, b2Impl⟩ := inlBound uniformBounds_9 u1
  obtain ⟨d, mvPolynomialInProof_20⟩ : ∃ d, morGt T = matrixInProof_275 v0 + matrixInProof_275 (aevalIdentity_14 ℚ b) + d := ⟨morGt T - _, (add_sub_cancel _ _).symm⟩
  have d1 : morGt T + matrixInProof_4 (-v0) - matrixInProof_275 (aevalIdentity_14 ℚ b) = d := by rw [mvPolynomialInProof_20, matrixIdentity_339, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((morGt T + matrixInProof_4 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (b2Impl i j)
  have d3 : (ssImpl T).map re - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (v0 + aevalIdentity_14 ℚ b)) d - matrixInProof_4 (s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b)) ∈ submoduleMatrix_6 ℝ (subInProof_7 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (submoduleMatrixMembership_4 primrecGtUnpair 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (submoduleMatrixMembership_5 t1.2.2.2 _ (matrixMemSubmoduleMatrix b1Impl) d (d1 ▸ Submodule.sub_mem _ u1 (matrixMemSubmoduleMatrix b1Impl)))))
    rw [one_smul, show ∀ y : subalgebraInProof_3 r ℝ, (ssImpl T + matrixInProof_12 y).map re = (ssImpl T).map re + y from fun _ => rfl, mvPolynomialInProof_20]
    simp only [matrixIdentity_339, map_add, map_neg, matrixIdentity_93, matrixIdentity_221, Rat.cast_inv, Rat.cast_ofNat]
    simp only [reindexIdentity, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, valueEqZero_72]
    module
  obtain ⟨l, k1Impl, k2Impl⟩ := inlBound spanBound_4 d3
  obtain ⟨v1, aevalEqOptionEquivLeft⟩ : ∃ v1, v1 = v0 + aevalIdentity_14 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, padEtaleLam_2⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b) + aevalIdentity_14 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := padEtaleLam_2 ▸ (hs0.add ((isSymmInProof_2 _ _ m1).smul _)).add (t1.2.1 _ k1Impl)
  have w2Impl : mulMembership 1 v1 s1 * submatrixIdentity_2 g r * (mulMembership 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (aMemSubring m1 w1Impl b1Impl (Submodule.smul_mem _ (2 : ℚ) k1Impl))
    rw [mulMembershipEqAdd_2 prodEqMul (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [mulMembershipIdentity_7 prodEqMul v1 hs1, aevalEqOptionEquivLeft, padEtaleLam_2]
    convert this using 2 <;> module
  have q1Impl : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, lieLeNorm⟩ : ∃ V, matrixInProof_323 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, q1Impl, aevalEqOptionEquivLeft, ev]
    show _ • aevalIdentity_14 ℚ v + _ • aevalIdentity_14 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixInProof_323 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, matrixEqAevalIdentity_2, q1Impl, padEtaleLam_2, mvPolynomialSubring, ev, reindexIdentity (_ • _), map_smul,
      LinearMap.smul_apply, ← reindexIdentity]
    show _ • aevalIdentity_14 ℚ S + _ + _ • aevalIdentity_14 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (idealMvPowerSeries_2 g × Fin r) * cardFactorial (idealMvPowerSeries_2 g × Fin r) (fpImpl (N + singleMembership (fn N))) = M1Impl at he d2
  generalize Fintype.card (Fin r × Fin r) * cardFactorial (Fin r × Fin r) (fpImpl (N + singleMembership (fn N))) = M2 at he k2Impl
  have x1 : ∀ i j, |matrixInProof_4 v1 i j| ≤ 1 + M1Impl := fun i j => by
    have : matrixInProof_4 v1 i j = morGt T i j - d i j := by rw [mvPolynomialInProof_20, aevalEqOptionEquivLeft, matrixIdentity_339, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have x2Impl : ∀ i j, |matrixInProof_4 s1 i j| ≤ (1 + M1Impl + M2 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * ((1 + M1Impl) * M1Impl)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (k2Impl i j)
    have h2 := abs_le.1 (cardAbsSub x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : matrixInProof_4 s1 i j = matrixInProof_4 (s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b)) i j + l i j := by rw [padEtaleLam_2]; simp [matrixInProof_4]
    simp only [← aevalEqOptionEquivLeft, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [M1Impl.cast_nonneg (α := ℝ)]
  have y0Impl : ∀ Y ≤ 1 + M1Impl + M2 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * ((1 + M1Impl) * M1Impl)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left z1Impl 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) v1 hs1)
  obtain ⟨lieInProof_138, c3Impl⟩ := existsDerivation hu 𝔩
  have submoduleExpSym := (normalizerInProof_2 hu c3Impl _).2 (continuousLinearMapInProof w2Impl)
  obtain ⟨y1Impl, y2, hRLeY⟩ := par lieInProof_138 𝔩 𝔪 v1 s1 N hs1 c3Impl cjImpl hm hN submoduleExpSym
  have maxInProof := (Nat.le_add_left _ _).trans he
  have q2Impl := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 q2Impl lieLeNorm is y0Impl
  have subIsSymm : (matrixInProof_323 ℚ W)ᵀ = matrixInProof_323 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, lieInProof_138, q0, (mul_one q).ge.trans (y0Impl 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun subIsSymm i) j),
    fun i j => (mulBoundInProof_21 (Y := 1 + M1Impl) lieLeNorm (by exact_mod_cast x1) i j).trans (by exact_mod_cast y0Impl _ (by omega)),
    fun i j => (mulBoundInProof_21 is x2Impl i j).trans (by exact_mod_cast y0Impl _ le_rfl), ?_, submoduleExpSym, fun h => (c3Impl _).2 (subgroupInProof_2 h w2Impl),
    wordInProof y1Impl maxInProof, wordInProof y2 maxInProof, wordInProof hRLeY maxInProof⟩
  rw [← inv_smul_smul₀ q2Impl v1, ← inv_smul_smul₀ q2Impl s1, ← lieLeNorm, ← is] at c3Impl
  exact c3Impl

end OptimalSubvarieties.PolynomialBounds
