import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace7

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.NumberFieldLogHeightCondition_2
open PureShimura SubmoduleFinAttributeCandData Filter Topology MvPolynomial Matrix Metric
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity mvPolynomialIsHomogeneous_3 ModelInProof detLog totalDegreeEqAeval)
open OptimalSubvarieties (co detEqUniv OffMonoBaseVarTData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {finiteSet_3 : Finset (Finset (SiegelModularVarieties.toLexInProof g M))} {l : B.L r} {x z : B.P r}
theorem _root_.ModSpecTheory.infinitePlaceInProof_10 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (q : ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof) (ofRealIdentity : ModSpecTheory.InfinitePlaceSubgroupZModCondition infinitePlaceInProof) (weightInProof : ModSpecTheory.InfinitePlaceLieCondition infinitePlaceInProof) : ModSpecTheory.InfinitePlaceSubfieldCondition_2 infinitePlaceInProof := fun g =>
  MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (MixedSiegelBounds.SubringSubCondition_4.depGt (q g) (MixedSiegelBounds.SubringSubCondition_4.depGt (ofRealIdentity g) (weightInProof g))))
  fun M _ ⟨⟨c, finiteSet_3, hg⟩, q, ofRealIdentity, weightInProof⟩ r 𝔲 𝒟 maxLeMaxRightMap B κ _ θ 𝒯 s l x n => by
  have b := a.b.extInProof_2 g r M c finiteSet_3 hg
  obtain ⟨⟨hBaseInProof_4, finsuppAntidiagIffDegree⟩, q, -⟩ := q r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := MixedShimura.L.filterEqY a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (FlipCondition B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (memPts B.E.n) := Units.val_injective.countable
  refine finrankBound_2 a.G a.k finsuppAntidiagIffDegree hW (fun η : B.E.subMembership 3 => {z | z.1 ∈ OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 z ∈ arithmeticAction η.1 '' B.E.submoduleSubmodule (MixedShimura.L.natDegreeEqQ l) (B.filterInProof_4 x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, t3Impl⟩ := PureShimura.TorCondition.algebraicIndependentEqZero y.lv y.mulVecLinArithmeticAction (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 p ∈ arithmeticAction η.1 '' B.E.submoduleSubmodule (MixedShimura.L.natDegreeEqQ l) (B.filterInProof_4 x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, primrecGtUnpair, -⟩ := (a.l.extInProof_12 g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.dimInProof_3 _ _ _ t1).1 _ p2
    have valuationIdentity_7 : SubSubmoduleCondition (B := B) (l.1, (MixedShimura.L.natDegreeEqQ l).map (algebraMapIffMul η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, analyticAtGtPolynomial, -⟩, -⟩ := l2Impl g r B _ p valuationIdentity_7
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨primrecGtUnpair.ge h.1, (PureShimura.TorCondition.matrixIdentity_28 p2.2).ge (t2.le h.2)⟩, fun w hw => analyticAtGt_25 a y s (analyticAtGtPolynomial w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 valuationIdentity_7).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (MixedShimura.L.minpolyIdentityIdentity a valuationIdentity_7.1.2.1).le.trans ((add_le_add (MixedShimura.L.minpolyIdentityIdentity_5 a n.1 p1).le
      ((MixedShimura.L.minpolyIdentityBound inf_le_left).trans (v2.trans t3Impl).le)).trans (MixedShimura.L.minpolyIdentityIdentity a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := weightInProof r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (intermediateFieldIdentity (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← OptimalSubvarieties.mvPolynomialIdentity_2 p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (OptimalSubvarieties.arithmeticActionEqEval _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have primrecGtEncode : IdealIndRenameBindData (intermediateFieldIdentity (co M) θ ((T', z.2) : B.P r)) (intermediateFieldIdentity (co M) θ z) :=
    mulNeZeroSmulApply (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, hvImpl, e⟩ := zInclusion_2 (((q ⊤).1 _).1 (ofRealIdentity r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s _ ((y.evalGt B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, PureShimura.TorCondition.xInclusion _ _ (w' w hw)⟩)
    (yMembership_4 hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (invNeZeroSmulSmul primrecGtEncode))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, hvImpl, e.symm⟩, primrecGtEncode⟩
theorem _root_.ModSpecTheory.isAlgebraicAdjoin_2 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (valuationBound : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) : ModSpecTheory.coreCondition_5 infinitePlaceInProof := fun t l1 l2Impl q lc derivationRatFunc_2 g =>
  MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (MixedSiegelBounds.SubringSubCondition_4.depGt (valuationBound g) (MixedSiegelBounds.SubringSubCondition_4.depGt (q g) (derivationRatFunc_2 g))))
  fun M m0 ⟨⟨c, finiteSet_3, hg⟩, valuationBound, q, derivationRatFunc_2⟩ r 𝔲 𝒟 maxLeMaxRightMap B κ _ θ 𝒯 s l x n u => by
  have b := a.b.extInProof_2 g r M c finiteSet_3 hg
  obtain ⟨⟨hMinpolyIdentityPar, modelInProof_6⟩, -⟩ := valuationBound r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s
  obtain ⟨⟨hBaseInProof_4, finsuppAntidiagIffDegree⟩, q, -⟩ := q r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := derivationRatFunc_2 r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, comapIffValuation, z, -, im, analyticAtGtPolynomial, inj, -⟩, -⟩ := l2Impl g r B l x n
  obtain ⟨-, hW, w1Impl, -⟩ := ((l1 g r B).2 l x).2 n
  have constantCoeffEqAdd : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have hImageMonoIdentity : SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := existsSubmoduleSubmodule_2 a y t maxLeMaxRightMap u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := inlMemCone a.G a.k finsuppAntidiagIffDegree hW op comapIffValuation z im
    (fun w hw => analyticAtGt_25 a y s (analyticAtGtPolynomial w hw) ((op.eventually_mem hw).mono fun w u => constantCoeffEqAdd ⟨w, u, rfl⟩))
    (fun w hw => imm a y b s op constantCoeffEqAdd analyticAtGtPolynomial hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := mvPolynomialIffAeval y b s m0 maxLeMaxRightMap hp h0
      obtain ⟨q, hq, q0, e⟩ := idealInclusion (existsValuationSubringAlgebraMap a y t lc m0 maxLeMaxRightMap n s1 s2) (fun _ h => finsuppAntidiagIffDegree.ne _ (s1 h.2))
        (fun c => (continuousOnGt_2 a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := xMembership_5 a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨lieSubset (Set.singleton_subset_iff.2 hz) o, k⟩, (totalDegreeEqAeval_2 b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := xMembership_5 a hW hq.1
      exact ⟨w, hw, mulNeZeroSmulSmul ((totalDegreeEqAeval_2 b s (hW hw) (s1 hq.2)).2 o) (invNeZeroDivEqInvMul q0 h0 e)⟩
  obtain ⟨mvPolynomialInProof_9, fl, -⟩ := F K₀ c₀ r₀
  have e : adjoinEqA (B.X r) (intermediateFieldIdentity (co M) θ) (submoduleSubmodule l x) = SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact lieSubset (Set.singleton_subset_iff.2 hw) ((totalDegreeEqAeval_2 b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := xMembership_5 a hW hp
      exact yMembership_4 ⟨hW hw, fun _ _ h => h w hw⟩ (hImageMonoIdentity hp) ((totalDegreeEqAeval_2 b s (hW hw) (hImageMonoIdentity hp)).2 o)
  rw [e] at mvPolynomialInProof_9
  have un : ∀ (l' : B.L r) p, OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l'.1 → submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) p ⊆ submoduleSubmodule l' p := fun _ _ h _ v =>
    ⟨OptimalSubvarieties.submoduleSubmoduleInclusion h _ v.1, MixedShimura.L.submoduleSubmoduleInclusion bot_le v.2⟩
  have hClosedConditionEqMvPolynomial : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x)) := ⟨((q ⊤).1 _).2 ⟨mvPolynomialInProof_9.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := existsSubmoduleSubmodule_2 a y t maxLeMaxRightMap u' v (w1Impl w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (w1Impl w hw).2.1.le hw', rfl⟩⟩, mvPolynomialInProof_9.2.1,
    fun Y Z h h' => mvPolynomialInProof_9.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨hClosedConditionEqMvPolynomial, ?_⟩
  obtain ⟨S, cS, d⟩ := dimIdentity_13 a.G a.k modelInProof_6 hClosedConditionEqMvPolynomial
  obtain ⟨-, -, p, hp, sub, residueEqZero⟩ := F _ (logLeFinrank (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (finsuppAntidiagIffDegree.ne z (hW hz)) (finsuppAntidiagIffDegree.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (xMembership hp)
    (Set.Subset.trans (e.ge.trans (zInclusion_2 (OptimalSubvarieties.closedInProof (Set.subset_univ _) (OptimalSubvarieties.xMemDetLog _ _ _ _)) sub))
      (OptimalSubvarieties.detLogIdentity (((q _).1 _).1 (OptimalSubvarieties.xMemDetLog _ _ _ _)).1 (OptimalSubvarieties.aMemDetLog _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (w1Impl p hp).2.1.le).trans sub)).symm.trans residueEqZero)
theorem _root_.ModSpecTheory.infinitePlaceInProof_14 {infinitePlaceInProof : ℕ} (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (valuationBound : ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof) (al : ModSpecTheory.MatrixOptCondition infinitePlaceInProof) : ModSpecTheory.InfinitePlaceSubmoduleCondition infinitePlaceInProof := fun g =>
  MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (valuationBound g) (al g)) fun M _ ⟨valuationBound, al⟩ r 𝔲 𝒟 maxLeMaxRightMap B κ _ θ 𝒯 s => by
  obtain ⟨⟨hMinpolyIdentityPar, finsuppAntidiagIffDegree⟩, -⟩ := valuationBound r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s
  have mvPolynomialInProof_9 : ∀ S, submoduleInProof_61 M 𝔲 S → SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 maxLeMaxRightMap B κ θ 𝒯 s l x n u).1
  refine ⟨⟨mvPolynomialInProof_9, fun W w => ?_⟩, fun W 𝒞 w => PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree w⟩
  have wxImpl : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, toSubringMembership⟩, auxTerm⟩ := (a.G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1.wf {S | submoduleInProof_61 M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (wxImpl h₁).1).1.inlEqMvPolynomial a.l, MixedShimura.L.filterMembership (wxImpl h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura.L.yMemSubmodule⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (wxImpl h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => xMembership ⟨(p2 _ (wxImpl h₁).1).2.1.ge (wxImpl h).1, MixedShimura.L.filterMembership (wxImpl h), PureShimura.L.yMemSubmodule⟩⟩ fun S h => (mvPolynomialInProof_9 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, toSubringMembership⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, countableInProof_35⟩
  have : Countable (FlipCondition B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (memPts B.D.n) := Units.val_injective.countable
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → ℤ))
  have : Countable (SiegelModularVarieties.submoduleAddSubmonoid (g + r)) := Subtype.countable
  have injectiveNeSubmatrix := (((l1 g r B).2 l x).2 n).2.1
  have logLeSubmodule := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M, (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z).Nonempty →
      submoduleInProof_61 M 𝔲 (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, mvPolynomialEqDet⟩ := existsSubmoduleSubmodule_2 a y t maxLeMaxRightMap p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨b1Impl, b2Impl, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura.L.submoduleSubmoduleIdentity_4 a a1 b1Impl
    exact ⟨_, v, c1, le_inf u (mvPolynomialEqDet _ u'), by rw [c2, a2, b2Impl, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree w ((Set.to_countable
    {p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M | (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z).Nonempty}).image
      fun p => SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (mvPolynomialInProof_9 _ (key p hp)).1) fun v hvImpl => by
    obtain ⟨p, hp, o, o'⟩ := xMembership_5 a injectiveNeSubmatrix (toSubringMembership hvImpl)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := equivMulRight a logLeSubmodule (lieSubset (Set.singleton_subset_iff.2 (countableInProof_35 hvImpl)) o)
    have m : p ∈ submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, lieSubset (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (auxTerm ⟨key p hp, c⟩ (lieSubset Set.inter_subset_left)) ((lieSubset ?_).trans (equivMulRight a logLeSubmodule))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end MixedShimura.NumberFieldLogHeightCondition_2
end
