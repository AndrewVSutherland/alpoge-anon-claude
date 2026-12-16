import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.RecThreePos

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open MvPolynomial PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2 mvPolynomialIsHomogeneous_3)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition closedBallMembership mulDivMulLeftEq subNeIffGt)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.ModSpecTheory.NumberFieldLieCondition_3 (infinitePlaceInProof : ℕ) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ (𝔥 : SiegelModularVarieties.Lie (g + r)) (N : ℕ), OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ∧ 𝔥 ≤ closedBallMembership ⊥ T ∧ OptimalSubvarieties.TotalDegreeCondition 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end MixedShimura.NumberFieldFinrankCondition_4
end
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2 mvPolynomialIsHomogeneous_3 isHomogeneousIdentity)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 NotInPrimeSubalgebraCondition submoduleInProof_3 MvPolynomialAevalCondition LieTCondition SubValuationSubringCondition DimFinrankCondition numberFieldHeight mvPolynomialInProof_7 mulDivMulLeftEq simpAllOneNeZero subNeIffGt valueNonneg_2 logIdentity_2 adjoinIffMvPolynomial numberFieldIntermediateField)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : SubmoduleFinAttributeCandData g}
variable (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (C : B.D.BaseBaseIsAlgebraicYData) (C' : B.E.BaseBaseIsAlgebraicYData)
variable {𝒟 C C'} {K : snocLast} (a : SubmoduleFrameSubalgebraEmbGraphData) (F : intermediateFieldAlgebraicNumbers_2 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.ModSpecTheory.monoDepGt_9 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (idealMembership : ModSpecTheory.NumberFieldLieCondition infinitePlaceInProof) (lc : ModSpecTheory.NumberFieldLieCondition_3 infinitePlaceInProof) (hb : ModSpecTheory.InfinitePlaceMvPolynomialCondition infinitePlaceInProof) (subMembershipBound : NumberFieldValuationSubringCondition_4) (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (recInProof_15 : ModSpecTheory.InfinitePlaceClosedCondition_2 infinitePlaceInProof) (cutHsPolynomialIdentity : ModSpecTheory.ClosedDimCondition_2 infinitePlaceInProof) (S : EvenAevalIdentityValuationData)
    (mk : ModSpecTheory.InfinitePlaceIsAlgebraicCondition infinitePlaceInProof S) (mvPolynomialEqAeval_2 : ModSpecTheory.IsAlgebraicSpecCondition infinitePlaceInProof S) (expIdentity_23 : NumberFieldSubalgebraCondition_4 S) (hyperfilterInProof_2 : NumberFieldSubmoduleCondition_5 S) (addBound_54 : NumberFieldSubalgebraCondition_10 S) (ofRealIdentity : ToRCondition S) : ModSpecTheory.SubfieldFiniteDimensionalCondition infinitePlaceInProof S := by
  classical
  intro g
  refine MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (MixedSiegelBounds.SubringSubCondition_4.depGt (finsuppAntidiagIffDegree g) (MixedSiegelBounds.SubringSubCondition_4.depGt (recInProof_15 g) (MixedSiegelBounds.SubringSubCondition_4.depGt (cutHsPolynomialIdentity g) (MixedSiegelBounds.SubringSubCondition_4.depGt (hb g)
    (MixedSiegelBounds.SubringSubCondition_4.depGt (idealMembership g) (MixedSiegelBounds.SubringSubCondition_4.depGt (lc g) (MixedSiegelBounds.SubringSubCondition_4.depGt (mk g) (mvPolynomialEqAeval_2 g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, finsuppAntidiagIffDegree, recInProof_15, cutHsPolynomialIdentity, hb, idealMembership, lc, mk, mvPolynomialEqAeval_2⟩ r 𝔲 𝒟 M3Impl B E V submoduleZMod hV
  have A := SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff a.G.f.coeffX_5
  have hu : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 M3Impl).1
  have hV' := OptimalSubvarieties.closedInProof (Set.subset_univ _) hV
  obtain ⟨⟨_, minpolyIdentity⟩, -⟩ := finsuppAntidiagIffDegree r 𝔲 𝒟 M3Impl B _ _ _ bs
  obtain ⟨ζ, ofApply_8, mvPolynomialEqAeval_2⟩ := mvPolynomialEqAeval_2 r 𝔲 𝒟 M3Impl B
  obtain ⟨ζ', hRec_2, mk⟩ := mk r 𝔲 𝒟 M3Impl B
  have subIff := (a.G.f.subIff_5 _ _ _ _ _ _ _ _ _ minpolyIdentity mvPolynomialEqAeval_2).2.2
  replace recInProof_15 := recInProof_15 r 𝔲 𝒟 M3Impl B _ _ _ bs V hV'
  obtain ⟨K, _, mulIdentity_290, hKMembership_4, F⟩ : ∃ (K : snocLast) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ intermediateFieldAlgebraicNumbers_2 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : snocLast := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have oneLeMulOfOneLeOfOneLe_2 : NumberField E := ⟨⟩
    have : NumberField E₀ := oneLeMulOfOneLeOfOneLe_2
    have m := adjoinIffMvPolynomial E₀ ![mvPolynomialInProof_7 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, numberFieldIntermediateField E₀ fun i => by
      fin_cases i
      exacts [OptimalSubvarieties.ThetaGaloisOrbits.isAlgebraicMvPolynomial M0, ofApply_8, hRec_2, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 M3Impl).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, M3Impl, hg.overSpec, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := OptimalSubvarieties.ThetaGaloisOrbits.isAlgebraicLeN a.G a.l a.b hg 𝒟
  obtain ⟨c1, idealMembership⟩ := idealMembership r
  obtain ⟨c2, expIdentity_23⟩ := expIdentity_23 B.D
  obtain ⟨c3Impl, addBound_54⟩ := addBound_54 B.E
  obtain ⟨c, l1, l2Impl, expLeNorm⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ c3Impl ≤ c := ⟨c1 + c2 + c3Impl, by omega⟩
  obtain ⟨mvPolynomialBound, lc⟩ := lc r
  obtain ⟨matrixInProof_81, hyperfilterInProof_2⟩ := hyperfilterInProof_2 B.D
  obtain ⟨algebraMapInProof, commuteInProof_2, hLNonneg, subMembershipBound⟩ := subMembershipBound _ (S.C B.D) M M0 M3Impl
  obtain ⟨C, cutHsPolynomialIdentity⟩ := cutHsPolynomialIdentity r 𝔲 𝒟 M3Impl B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := ringHomBound (K := K) (OptimalSubvarieties.closedInProof mulIdentity_290 hV)
  obtain ⟨EqvSymCondition, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨continuousGtFderiv, valuationBound_5⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.metricStrictBound a.G.f.coeffX_5 K
  obtain ⟨N, inlInr_2, aIdentity_10⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.aIdentity_10 K
  obtain ⟨mvPolynomialBound_4, eXImpl, ofRealIdentity⟩ := existsNumberFieldSubmoduleSubmodule (B := B) (M := M) a b ofRealIdentity hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |EqvSymCondition| + |matrixInProof_81| + |algebraMapInProof| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have B2Impl : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have A0Impl : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨valuationSubringTotalDegree, hIdealMembershipIdentity⟩ := idealMembership _ A0Impl
  have lamIdentity := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg commuteInProof_2
  have α0 := valueNonneg_2 α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have submoduleInProof_24 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|continuousGtFderiv| + Real.log N + n ^ 3 * (Real.log commuteInProof_2 + W) + (n + 1) * W + 1 + ht α + |algebraMapInProof|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ mvPolynomialBound⌉₊ + mvPolynomialBound_4 * finrank ℚ K ^ eXImpl + (valuationSubringTotalDegree + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * mvPolynomialBound + eXImpl,
    fun d p hp dl matrixCons => or_iff_not_imp_right.2 fun hGt_20 => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, subgroupInProof, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have inlInProof : x ∈ B.X r := ⟨subgroupInProof.1, ex ▸ pm.2⟩
  have ratFuncEqTop : ∀ {κ : Type} (v : κ → ℂ), IdealIndRenameBindData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have idealMvPolynomial_4 : IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) p) (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) x) :=
    neIffMulNeZeroIff ((𝒟.sep _ pm.1 _ subgroupInProof.1).2 (OptimalSubvarieties.xMembership _ subgroupInProof)) (ex ▸ ratFuncEqTop _)
  obtain ⟨IsCMConditionUniformBoundsCondition, ballInProof⟩ := (((subIff (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, inlInProof, idealMvPolynomial_4⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, derivationMvPolynomial⟩ := OptimalSubvarieties.ThetaGaloisOrbits.finrankPos A E K mulIdentity_290 dl (mulDivMulLeftEq idealMvPolynomial_4)
  have subalgebraInProof_15 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, prodEqMul⟩ := F.zModIff a inlInProof subalgebraInProof_15 fun i => hk ▸ adjoinIffMvPolynomial K _ i
  obtain ⟨isAlgebraicInProof_151, natAddEqOne⟩ := hn k (subalgebraInProof_15 F.z) m1
  have hRec : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ SubValuationSubringCondition 𝔲 valuationSubringTotalDegree x'.1 ∧ ¬ H.MatrixDerivationCondition B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s cjImpl => not_or.1 fun u => by
    refine hGt_20 ⟨σ, x', fun t m => s t (mulIdentity_290 m), ⟨pm, cjImpl.2.1, simpAllOneNeZero (fun z => minpolyIdentity.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [subNeIffGt cjImpl, mulDivMulLeftEq idealMvPolynomial_4]; ext i; simp [rtImpl])⟩, u.imp
      (fun ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ => ⟨𝔫, n1, n2Impl, toNNRealSubmodule, OptimalSubvarieties.prodLeDegree powBoundInProof_3 (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ =>
        ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨subringInProof_24, evalEqOne⟩ := hRec (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨inlInProof, inlInProof, ratFuncEqTop _⟩
  clear hGt_20
  replace isAlgebraicInProof_151 : ∀ i, IsAlgebraic ℚ (etaleLam 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec isAlgebraicInProof_151 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, prodEqMul i⟩ : k))
  obtain ⟨k₁, _, hSnocLastNumberField_2, hHMembership, natAddEqOne, hSnocLastNumberField⟩ : ∃ (k₁ : snocLast) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, etaleLam 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (numberFieldHeight k (etaleLam 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := numberFieldIntermediateField k isAlgebraicInProof_151
    have u : (numberFieldHeight k (etaleLam 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (prodEqMul i)).trans (s' _ (prodEqMul i)).symm))
      (OptimalSubvarieties.ThetaGaloisOrbits.ncardLeFinrank k _ fun i => adjoinIffMvPolynomial k (etaleLam 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans natAddEqOne
    exact ⟨_, this, le_sup_left, adjoinIffMvPolynomial k _, u, OptimalSubvarieties.ThetaGaloisOrbits.valuationIffTotalDegree A k isAlgebraicInProof_151 u⟩
  obtain ⟨y, pts⟩ : ∃ y, MvPolynomialAevalCondition M x.1 k₁ y := ⟨_, (F.pts inlInProof (subalgebraInProof_15.trans hSnocLastNumberField_2) hHMembership).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = rtImpl ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, prodEqMul (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, primrecGtEncode, e4⟩, lv⟩ := subMembershipBound _ inlInProof.2 k ω (subalgebraInProof_15 F.powMemAddSubmonoid) (subalgebraInProof_15 F.wittVectorLow) hω
  obtain ⟨integerInProof_28, hInl⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ncardLeFinrank K k fun i => prodEqMul (.inl i)
  obtain ⟨𝒮, hMem_30, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = numberFieldHeight K (rtImpl (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) x)) \ {rtImpl (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨integerInProof_28.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ integerInProof_28.diff]; exact (Set.ncard_le_ncard Set.diff_subset integerInProof_28).trans hInl⟩
  have naturalInProof_38 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, SubDegCondition, countInProof⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := OptimalSubvarieties.ThetaGaloisOrbits.oneLeLam_3 𝒮 (fun i finiteIndexInProof => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ rtImpl (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) x') = finiteIndexInProof ∧
      LieTCondition 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ mulIdentity B.E (((β * 2 ^ i) ^ 2) ^ c) (B.filterInProof_4 x') (B.filterInProof_4 x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have logLeSubmodule : 2 ≤ β * 2 ^ i := B2Impl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine mvPolynomialLeFinrank logLeSubmodule (fun f => cutHsPolynomialIdentity x inlInProof (SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M))) (aevalIdentity_2 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans logLeSubmodule)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, cjImpl⟩, e, nb⟩ := hS t ht
      obtain ⟨e', gam_2⟩ := (subIff σ (hσ _ hKMembership_4)).2 x _ cjImpl
      obtain ⟨v, j⟩ := (gam_2 E fun t m => hσ t (mulIdentity_290 m)).2 V hV
      exact ⟨x', ⟨v.1 (IsCMConditionUniformBoundsCondition.1 hp), e', nb⟩, fun u => matrixCons (ballInProof (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (SubDegCondition.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have y0Impl := valueNonneg_2 y
  have z0 := valueNonneg_2 z
  have mulMemToSubmodule : 0 ≤ logDiscr_2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + logDiscr_2 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w1Impl w2Impl submoduleExpSym => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w1Impl (sq_nonneg _)) ((aevalEqPolynomial_2 B2Impl countInProof u v).2.2.2 s w2Impl submoduleExpSym)
  have aMemIntermediateField_2 := fun i u c' v w w1Impl => le i u c' v w 0 w1Impl le_rfl (sq_nonneg _)
  simp only [add_zero] at aMemIntermediateField_2
  have e1 := valuationBound_5 _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log commuteInProof_2 + Y)))
    hk hMem_30 fun finiteIndexInProof h' k' _ kkImpl transApply => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := hMem_30.le h'
      obtain ⟨j1Impl, j2Impl⟩ := hj fun i => σ₀ (rtImpl (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M) x) i)
      refine OptimalSubvarieties.ThetaGaloisOrbits.submoduleGtLog A a.wt K k k' hk inlInr_2 aIdentity_10 isAlgebraicInProof_151 natAddEqOne s0 kkImpl transApply (by positivity) fun σ s1 s2 k₃ _ hAbsLeIdentity_2 maxLeMaxRightMap modelInProof => ?_
      generalize j _ = i at j1Impl j2Impl ⊢
      obtain ⟨x', cjImpl, e⟩ := F.cjImpl a s1 inlInProof
      have e' := (subNeIffGt cjImpl).trans (funext s2)
      obtain ⟨p1, q1Impl⟩ := F.pts inlInProof (subalgebraInProof_15.trans hAbsLeIdentity_2) maxLeMaxRightMap
      obtain ⟨p2, q2Impl⟩ := F.pts cjImpl.2.1 (subalgebraInProof_15.trans hAbsLeIdentity_2) (e ▸ modelInProof)
      have hy := (logIdentity_2 a.h0 fun i => (p1.2.2 i).trans (pts.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + logDiscr_2 k by linarith)
      have hz := (logIdentity_2 a.h0 fun i => (q1Impl.2 i).trans (primrecGtEncode.2 i).symm).trans_le (show ht z ≤ ht y + ht z + logDiscr_2 k by linarith)
      have A2 := (aevalEqPolynomial_2 B2Impl countInProof j1Impl l1).2.1.trans' B2Impl
      rw [← e]
      rcases j2Impl with rfl | instValuationSubringMax
      · by_cases o : x'.1 ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) x.1)
        · refine OptimalSubvarieties.ThetaGaloisOrbits.submoduleInProof_3.mono (submoduleLog a.wt hLNonneg ((expIdentity_23 _ A0Impl _ _ k₃ _ q1Impl q2Impl.1).resolve_left evalEqOne) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.signIdentity inlInProof cjImpl.2.1 (e'.trans_ne ne) o ((lv _ cjImpl.2.1.2 O v (valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [aMemIntermediateField_2 0 j1Impl _ l2Impl _ hz]
        · exact ((hIdealMembershipIdentity 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (hRec _ _ s1 cjImpl).1).mono (fun O m => ⟨valuationSubringSymmApplyApply m .inl, trivial, .inl o⟩)
            (by linarith [aMemIntermediateField_2 0 j1Impl _ l1 _ hy])
      obtain ⟨_, relIndexNeZero⟩ := idealMembership _ A2
      rcases (relIndexNeZero 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, w1Impl, w⟩
      · exact w.mono (fun O m => ⟨valuationSubringSymmApplyApply m .inl, trivial⟩) (by linarith [aMemIntermediateField_2 i j1Impl _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, f3Impl, f4⟩ := logDiscrIdentity σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ hAbsLeIdentity_2 (subalgebraInProof_15 u)) fun i => modelInProof (.inr (.inl i))
      rcases addBound_54 _ A2 _ _ k₀ (k ⊔ k₀) ⟨filterMembership_2 cjImpl.2.1, inferInstance, s1 _ F.hEMembership_4 ▸ f3Impl _ (subalgebraInProof_15 F.hEMembership_4), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.subalgebraMatrixOfReal s1 cjImpl) (s, t)) (f3Impl _ (prodEqMul (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨filterMembership_2 inlInProof, inferInstance,
          le_sup_left (a := k) (subalgebraInProof_15 F.hEMembership_4), fun s t => le_sup_left (a := k) (prodEqMul (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (instValuationSubringMax ⟨x', ⟨σ, s1, cjImpl⟩, e', ⟨𝔮, N₁, w1Impl.trans (aevalEqPolynomial_2 B2Impl countInProof j1Impl l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (aevalEqPolynomial_2 B2Impl countInProof j1Impl expLeNorm).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hAbsLeIdentity_2 f4)).1 v).mono (fun O m => symmApplyApplySurjective (valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i j1Impl _ expLeNorm (logDiscr_2 k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have le1Impl : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + logDiscr_2 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + logDiscr_2 k) / β + Y :=
    fun c' v u w => (aMemIntermediateField_2 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (aevalEqPolynomial_2 B2Impl countInProof (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := hyperfilterInProof_2 _ k z _ primrecGtEncode (((expIdentity_23 _ A0Impl _ _ k z primrecGtEncode primrecGtEncode.1).resolve_left evalEqOne).mono (fun _ => .inl) (le1Impl _ l2Impl _ (by linarith)))
  have e3Impl := hb k k₁ (Sum.elim (fun i => ⟨_, subalgebraInProof_15 (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ inlInProof.2 (bs.model.ne _ inlInProof.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (rtImpl ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, subalgebraInProof_15 (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (IsCMConditionUniformBoundsCondition.1 hp) y _ (subalgebraInProof_15 F.z) m1 pts nm
    (recInProof_15 x (IsCMConditionUniformBoundsCondition.1 hp) fun u => matrixCons (ballInProof u)) (((a.wt k).2.2.2 k₁ _ _ n hSnocLastNumberField_2).2 hSnocLastNumberField (((hIdealMembershipIdentity 𝔲 _ _ k₁ y y hu pts pts).2.resolve_right subringInProof_24).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (le1Impl _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, subalgebraInProof_15 (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← logIdentity_2 a.h0 (y := α) (y' := fun i => (⟨_, subalgebraInProof_15 (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at e3Impl
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have derivationInProof_10 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 naturalInProof_38
  have e5 := ackBound (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) y0Impl z0 (valueNonneg_2 ω) mulMemToSubmodule (Nat.cast_nonneg n) derivationInProof_10 lamIdentity lL α0 ContainsSpecialLinearPtsCondition
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ derivationInProof_10 le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ derivationInProof_10 (by omega)) submoduleInProof_24) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) e4 (hβ ▸ e3Impl)
  obtain ⟨𝔥, N', s1, s2, s3Impl, s4Impl⟩ := lc _ k₁ y pts
  refine ofRealIdentity p x.1 𝔥 N' k pm subgroupInProof s1 s2 s3Impl (fun i => ex ▸ prodEqMul (.inr (.inr (.inr i)))) _ (maxLeFinitePlace d1 (by positivity) derivationMvPolynomial (s4Impl.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ e5) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast hSnocLastNumberField
  linarith
end MixedShimura.NumberFieldFinrankCondition_4
end
