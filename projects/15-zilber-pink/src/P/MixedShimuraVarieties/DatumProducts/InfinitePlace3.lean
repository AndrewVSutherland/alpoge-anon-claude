import P.MixedShimuraVarieties.MixedCaseAssembly.Matrix
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open PureShimura SubmoduleFinAttributeCandData Matrix
open SiegelModularVarieties (IdealIndRenameBindData Pt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}

theorem mulIdentity_18 (a : SubmoduleFrameSubalgebraEmbGraphData) {γ γ' : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) (h' : OptimalSubvarieties.baseVarInProof γ') (δ δ' : memPts B.D.n) (hp : p ∈ B.X r) :
    valuationStrictBound γ' δ' (valuationStrictBound γ δ p) = valuationStrictBound (γ' * γ) (δ' * δ) p := Prod.ext (OptimalSubvarieties.arithmeticActionIdentity a.G a.l h h' hp.1).symm (TorCondition.arithmeticActionIdentity _ _ _).symm
theorem xMembership (h : p ∈ W) : p ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M W :=
  ⟨1, one_mem _, 1, one_mem _, p, h, Prod.ext (OptimalSubvarieties.arithmeticActionEqEval _).symm (TorCondition.arithmeticActionEqEval _).symm⟩
theorem equivMulRight (a : SubmoduleFrameSubalgebraEmbGraphData) (h : W ⊆ B.X r) (s : V ⊆ SubmoduleFinAttributeCandData.fixedFieldMemIcc M W) : SubmoduleFinAttributeCandData.fixedFieldMemIcc M V ⊆ SubmoduleFinAttributeCandData.fixedFieldMemIcc M W := by
  rintro _ ⟨γ, u, δ, v, z, c, rfl⟩
  obtain ⟨γ', u', δ', v', z, d, rfl⟩ := s c
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', z, d, mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l u') (OptimalSubvarieties.baseVarInProof_2 a.l u) _ _ (h d)⟩
theorem arithmeticActionIdentity_20 (a : SubmoduleFrameSubalgebraEmbGraphData) (h : W ⊆ B.X r) {γ δ} (u : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) (v : δ ∈ B.D.subMembership M) :
    SubmoduleFinAttributeCandData.fixedFieldMemIcc M (valuationStrictBound γ δ '' W) = SubmoduleFinAttributeCandData.fixedFieldMemIcc M W := by
  refine (equivMulRight a h ?_).antisymm ?_
  · rintro _ ⟨z, c, rfl⟩
    exact ⟨γ, u, δ, v, z, c, rfl⟩
  · rintro _ ⟨γ', u', δ', v', z, c, rfl⟩
    have w := mul_mem u' (inv_mem u)
    refine ⟨_, w, _, mul_mem v' (inv_mem v), _, ⟨z, c, rfl⟩,
      .symm ((mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l u) (OptimalSubvarieties.baseVarInProof_2 a.l w) _ _ (h c)).trans ?_)⟩
    rw [inv_mul_cancel_right, inv_mul_cancel_right]; rfl
theorem submoduleSubmoduleInclusion (h : l ≤ l') (p : B.P r) : submoduleSubmodule l p ⊆ submoduleSubmodule l' p := fun _ u => ⟨OptimalSubvarieties.submoduleSubmoduleInclusion h.1 _ u.1, u.2.1, TorCondition.submoduleBound h.2 u.2.2⟩
theorem existsSubmoduleSubmodule (a : SubmoduleFrameSubalgebraEmbGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (maxLeMaxRightMap : 3 ∣ M) (h : IntegralIdentityLogCondition l q) (u : p ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l q)) :
    ∃ l', (IntegralIdentityLogCondition l' p ∧ submoduleSubmodule l' p ⊆ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l q)) ∧ ∀ 𝔲, OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l'.1 := by
  obtain ⟨γ, g1, δ, g2, z, hz, rfl⟩ := u
  obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ (OptimalSubvarieties.baseVarInProof_2 a.l g1) δ (AdelicGaloisAction.subMembershipLePow maxLeMaxRightMap g2)
  obtain ⟨l', cjImpl, -, -, t3Impl⟩ := t2 l
  obtain ⟨n, k⟩ := ((l1 g r B).2 l q).1 h
  obtain ⟨n', e, -⟩ := (((l1 g r B).2 l q).2 n).2.2.1 z hz
  obtain ⟨-, univPiFinset, ltOfLeOfNeSubAddCancel, -⟩ := t3Impl z n'
  refine ⟨l', ⟨univPiFinset ((k z).1 hz), ltOfLeOfNeSubAddCancel.ge.trans ?_⟩, (OptimalSubvarieties.traceDivisibility a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l g1) cjImpl).2.1⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨γ, g1, δ, g2, w, e.le hw, rfl⟩

theorem infinitePlaceInProof_6 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) : SubgroupCanonicalHeightsCondition := by
  intro cjImpl t fractionRingAlgebraMap l1 _ _ fx _ _ al mvPolynomialBound_2 cm S mk g
  refine OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 maxLeMaxRightMap B
  obtain ⟨boundedDegreePolynomial, az⟩ := (S.C B.D).base M M0 maxLeMaxRightMap
  replace al := al r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ boundedDegreePolynomial
  obtain ⟨ζ₁, z1Impl, mk⟩ := mk r 𝔲 𝒟 maxLeMaxRightMap B
  obtain ⟨isOfFinOrderInProof_8, z0, pairIdentity⟩ := monicEqAlgebraMap (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.1 (OptimalSubvarieties.powMemAlgebraicNumbers M0)) az
  obtain ⟨ζ, z, f⟩ := monicEqAlgebraMap z0 z1Impl
  have b := a.b.extInProof_2 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, IntegralIdentityLogCondition l p → SubSubmoduleCondition l p := fun h => ((L2 _ _).1 h).1
  have hFibIdentity : ∀ {l : B.L r} {p}, IntegralIdentityLogCondition l p → submoduleSubmodule l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have hImageMonoIdentity : ∀ {l : B.L r} {p}, IntegralIdentityLogCondition l p → SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := existsSubmoduleSubmodule a t l1 maxLeMaxRightMap h u
    hFibIdentity k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, xMembership ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.extInProof_3 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.coefficientNormInProof_4 g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.extInProof_8 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, IntegralIdentityLogCondition (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, filterMembership u, fun _ _ _ _ => trivial, L.yMemSubmodule⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => xMembership ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (hImageMonoIdentity (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := degreeEqN 𝒟
    have cc : ∀ k, ContinuousOn (fun T => OptimalSubvarieties.co M T k) (OptimalSubvarieties.detEqUniv g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, algebraicNumbers_5 a.G.f.subgroupInProof_21 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (hImageMonoIdentity h v).1).pow _)
      (((x.differentiableMulVecLin B.D).2.1 _ (boundedDegreePolynomial.differentiableAtGtTop i.2).1).1.comp continuousOn_snd fun p v => (hImageMonoIdentity h v).2))
      (fun p v => matrixNeZero_7 (𝒟.evalIffFilter (hImageMonoIdentity h v).1) (boundedDegreePolynomial.model.ne _ (hImageMonoIdentity h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := existsSubmoduleSubmodule a t l1 maxLeMaxRightMap h v
    refine closure_mono (fun w m => ?_) (mvPolynomialBound_2 g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (matrixEqMul_29 (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (kMembership_5 hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 maxLeMaxRightMap m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := existsSubmoduleSubmodule a t l1 maxLeMaxRightMap h m
    exact equivMulRight a (hFibIdentity h) ((submoduleSubmoduleInclusion (l := lieInProof_2 𝔲 p) ⟨sup_le (k.1.1.subDepLeU a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := pairIdentity σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.conjInProof g r M M0 hg.overSpec σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 maxLeMaxRightMap s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := matrixMapMul_2 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have k1Impl := (L1 p hp).2.2.2
    have k2Impl := (L1 _ c0.2.1).2.2.2
    rw [(a.b.conjInProof_29 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (cjImpl S B.E σ _ _ w n).1, ← k1Impl] at k2Impl
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel k2Impl).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, submoduleZMod_2, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g r B
    choose 𝒩 memPts_5 subringInProof_503 using fun p : memPts B.E.n × B.D.IsCompactIndLinearIndependentYData => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have singleMembership := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.subMembership M).subgroupOf (B.D.subMembership 1) => k.out.1).prod
      (submoduleZMod_2.biUnion fun p _ => memPts_5 p))).image fun k => SubmoduleFinAttributeCandData.fixedFieldMemIcc M (valuationStrictBound k.1⁻¹ k.2.1⁻¹ '' {z | IntegralIdentityLogCondition k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, k1Impl, k2Impl⟩ := fractionRingAlgebraMap q (hFibIdentity h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, t3Impl, univPiFinset⟩ := t2 l
    obtain ⟨-, ltOfLeOfNeSubAddCancel, powBoundInProof_10, -⟩ := univPiFinset q (no h)
    obtain ⟨γ', continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := (hs γ g1).2
    have liftExistsNatGe := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.subMembership M).subgroupOf (B.D.subMembership 1))
      (QuotientGroup.mk ⟨δ, AdelicGaloisAction.subMembershipLePow (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨continuousLinearMapInProof, ⟨QuotientGroup.mk ⟨δ, AdelicGaloisAction.subMembershipLePow (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion k1Impl ((subringInProof_503 k l' _ k2Impl (t3Impl N sz)).1 (ltOfLeOfNeSubAddCancel h))⟩,
      .trans (congrArg _ ?_) (arithmeticActionIdentity_20 a (hFibIdentity h) decayLog liftExistsNatGe)⟩
    rw [show {z | IntegralIdentityLogCondition l' z} = valuationStrictBound γ δ '' submoduleSubmodule l q from powBoundInProof_10 ▸ Set.ext fun z => (((L2 _ _).1 (ltOfLeOfNeSubAddCancel h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => mulIdentity_18 a g1 (OptimalSubvarieties.baseVarInProof_3 a.l subgroupInProof_2) _ _ (hFibIdentity h u)
end MixedShimura.MatrixSpanBoundCondition
