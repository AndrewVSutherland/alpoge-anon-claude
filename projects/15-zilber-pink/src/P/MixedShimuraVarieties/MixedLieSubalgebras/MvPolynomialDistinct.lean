import P.MixedShimuraVarieties.MixedLieSubalgebras.Small
import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.DatumProducts.MonoDepGt
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData MixedShimuraBounds MixedShimuraBounds.MaxSizeSynthInstanceTheory
open PureShimuraBounds (ContainsSpecialLinearImpl A ElimCardValuationSubringCondition MatrixCardCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties (boundedDegreeMembership co optionEquivLeftEqZero)
open OptimalSubvarieties.C (invNeZeroSmulSmul mulNeZeroSmulSmul)
variable {g r M : ℕ}

theorem prodGt_73 {𝔲 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) {c c'} (h : IdealIndRenameBindData c c') : IdealIndRenameBindData (optionEquivLeftEqZero 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : optionEquivLeftEqZero 𝒟.α c' = _) ▸ OptimalSubvarieties.C.powNeZeroDegreeIdentity n h
theorem mulGt_17 {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : IdealIndRenameBindData a a') (p : IdealIndRenameBindData (evalEqSuccAbove a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := mulNeZeroSmulSmul (mulNeZeroMulMulMulCommMap (invNeZeroSmulSmul h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {E₂ : Dt} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem oneLtLog (valuationLtOne_3 : SubgroupZModCondition_2 e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := uEqElimBound e u
  rwa [elimBoundEqX, elimBoundIdentity, ← elimBoundIff valuationLtOne_3]
theorem aevalIffArithmeticAction (x : LieCanonicalHeightsAddBoundGraphData) (valuationLtOne_3 : SubgroupZModCondition_2 e) (maxLeMaxRightMap : 3 ∣ M) {𝔲 subInProof_188 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (onBaseInProof : OptimalSubvarieties.distLeAdd g r M subInProof_188) {𝒮 fderivGtValuationBound}
    (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒮) (andInProof_2 : OptimalSubvarieties.OffMonoBaseVarTData (g + g) (r + r) M fderivGtValuationBound) {π₁ π₂ : OptimalSubvarieties.elimAddCases (g + g) (r + r) M → OptimalSubvarieties.elimAddCases g r M}
    (hπ : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, ∀ T' ∈ OptimalSubvarieties.detEqUniv g r, ∀ k, co M (boundedDegreeMembership T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (injectiveIdentity : ∀ k k' : OptimalSubvarieties.elimAddCases g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 finiteSet hBaseInProof_4} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' finiteSet) (b₂ : B₂.D.Base M Θ hBaseInProof_4) {𝔥 U} {G : CoeffConstantZeroCondition E₂.n} {W}
    (mapDomainEqDegree : ∀ (z : B.P r) (z' : B'.P r), IntegralIdentityLogCondition (B := B₂) (𝔥, U) (boundedDegreeMembership z.1 z'.1, degreeOfEqMinpoly e z.2 z'.2) ↔ KeepKeepData B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ IntegralIdentityLogCondition (B := B₂) (𝔥, U) z) (hLowIff : ∀ X, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 X → ∃ T T', X = boundedDegreeMembership T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin onBaseInProof.n × Fin n' → ℂ)) :
    (∃ z z', KeepKeepData B B' e₂ 𝔥 G z z' ∧ IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ z) v.1 ∧ IdealIndRenameBindData (intermediateFieldIdentity onBaseInProof.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ fixedFieldMemIcc M W, IdealIndRenameBindData (intermediateFieldIdentity (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      MatrixCardCondition B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ MatrixCardCondition B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ onBaseInProof.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), KeepKeepData B B' e₂ 𝔥 G z z' → (z.1 ∈ OptimalSubvarieties.detEqUniv g r ∧ z'.1 ∈ OptimalSubvarieties.detEqUniv g r) ∧ elimBound_2 e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.addIff_5 _ _).1 t.1.1, ((B₂.prodIdentity_2.2.1 _ _).1 ((mapDomainEqDegree _ _).2 t).2.1).2⟩
  have ratFuncEqTop : ∀ {κ : Type} (c : κ → ℂ), IdealIndRenameBindData c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := mulGt_17 (prodGt_73 𝒟 (ratFuncEqTop _)) q
    obtain ⟨s', hValueNeZero_29, q'⟩ := mulGt_17 (prodGt_73 onBaseInProof (ratFuncEqTop _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (elimBound_2 e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(boundedDegreeMembership z.1 z'.1, degreeOfEqMinpoly e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((mapDomainEqDegree _ _).2 t), Prod.ext (OptimalSubvarieties.arithmeticActionEqEval _).symm (TorCondition.arithmeticActionEqEval _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, hValueNeZero_29, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, elimBoundEqX, elimBoundIdentity]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨lamSubmodule, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := hLowIff T o.1
  obtain ⟨u, u', rfl⟩ := uEqElimBound e u
  have tendstoGtAtTop_2 := (mapDomainEqDegree (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ tendstoGtAtTop_2
  replace pa := mulNeZeroSmulSmul (mulNeZeroMulMulMulCommMap (((andInProof_2.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (TorCondition.aevalMemO (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := OptimalSubvarieties.C.finsuppSupportedIUnionNe andInProof_2 o.1.1
  have n2Impl := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n2Impl
  have p1 := natDegreeNeEval_2 (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := natDegreeNeEval_2 (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) n2Impl
  rw [show co M (boundedDegreeMembership T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (submoduleInProof_8.off _ m).2 none
  obtain ⟨i', hi'⟩ := (submoduleInProof_8.off _ m').2 none
  have p3Impl := natDegreeNeEval_2 (fun k => injectiveIdentity k (none, i') (.inr rfl)) hi' p1 (OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 m)
  have primrecGtPair := natDegreeNeEval_2 (b' := c) (a' := c') (fun k => (injectiveIdentity (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 m')
  have grpOverEqSpan : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → IdealIndRenameBindData (θ u) (θ fun i => v (e (.inl i))) ∧
      IdealIndRenameBindData (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (mulNeZeroSmulSmul p2 (invNeZeroSmulSmul ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (subMembershipIff_2 valuationLtOne_3 x.lv maxLeMaxRightMap _).1 d
    have := (elimBoundIff valuationLtOne_3 _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (oneLtLog valuationLtOne_3 n).1).2 ⟨ε, d1, by rw [arithmeticActionEqElimBound, elimBoundEqX]⟩, (b'.sep _ this.2 _ (oneLtLog valuationLtOne_3 n).2).2 ⟨ε', d2, by rw [arithmeticActionEqElimBound, elimBoundIdentity]⟩⟩
  exact ⟨_, _, tendstoGtAtTop_2, (funext q).symm.subst (mulNeZeroMulMulMulCommMap (prodGt_73 𝒟 p3Impl) (mulNeZeroSmulSmul (grpOverEqSpan _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (mulNeZeroMulMulMulCommMap (prodGt_73 onBaseInProof primrecGtPair) (mulNeZeroSmulSmul (grpOverEqSpan _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem mvPolynomialDistinct_10 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (l1 : LieMinpolyIdentityCondition) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (mu : MixedSiegelBounds.ValuationConditionSubCondition_2) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition)
    (fa : ∀ S, ContainsSpecialLinearCondition S → ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ i : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S i)) : LieCondition_5 := by
  rintro F S pxImpl ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨finiteTypeEqSpec, mulBoundInProof⟩ subInProof_188 onBaseInProof B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ mulBoundFt ⟨N, nlImpl, totalDegreeIffEval⟩ hLowIff
  dsimp only at *
  have grImpl := pxImpl.grImpl.tosubmoduleCompletion
  obtain ⟨factorialBoundIdentity, matrixGeneralLinearGroup_2, rR, CoreConditionGeneralPosition⟩ := MixedSiegelBounds.repEqTop.factorialBound lv finiteTypeEqSpec.1
  replace factorialBoundIdentity : ContainsSpecialLinearImpl R := factorialBoundIdentity
  have maxLeMaxRightMap : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, valuationBound_151, t₀⟩ := (em (∃ z z' : _ × _, KeepKeepData (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have R2Impl : R + R ≤ F R := (PureShimuraBounds.K.containsSpecialLinearIntermediate factorialBoundIdentity _).trans ((MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R).trans (grImpl.le R))
  have a2 := rStrictBound grImpl (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := powBoundInProof_28 grImpl (Nat.zero_le 5) _
  have hSa := finiteTypeEqSpec.1.2
  obtain ⟨D₂, e, valuationLtOne_3, sd⟩ := pd B.D B'.D R mulBoundInProof.1 sa'.1
  obtain ⟨B₂, rfl, constantCoeffEqAdd⟩ := pxImpl.ambientImpl_2 (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, logDetGt, mapDomainEqDegree⟩ := existsSingleIdentity (r := r) a x smImpl grImpl pxImpl.red valuationLtOne_3 p₂ (matrixInProof_221 mulBoundInProof (by omega)) (matrixInProof_221 sa' (by omega)) constantCoeffEqAdd (castLeMatrix s₂ (by omega)) G
  replace logDetGt := logDetGt N (by omega) _ (L.submoduleSpanInduction t₀.2) totalDegreeIffEval
  replace mapDomainEqDegree := mapDomainEqDegree 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ PureShimuraBounds.casesZero F R := ((MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans (grImpl.le _)).trans
    ((powBoundInProof_66 grImpl (powBoundInProof_66 grImpl (m := 7) le_rfl)).trans (powBoundInProof_28 grImpl (by omega) R))
  generalize F^[5] _ = Y at a7 logDetGt fin
  have rangeInclusionDep := rStrictBound grImpl Y
  have y : ContainsSpecialLinearImpl Y := le_trans factorialBoundIdentity (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, fderivGtValuationBound, hg₂⟩ := (go (g + g)).adjoinIdentity_2 M lv
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒮 hg
  have andInProof_2 := a.b.extInProof_2 _ (r + r) M c₂ fderivGtValuationBound hg₂
  obtain ⟨π₁, π₂, hπ, injectiveIdentity⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨andInProof, d1, d2⟩ := mu _ M c₂ fderivGtValuationBound hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have e4 := (ackBoundPowBound grImpl (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S pxImpl.evalMemMul _ M lv.adjoinIdentity_2 ⟨r + r, ⊥, andInProof, B₂⟩
  have H := ht _ M lv.adjoinIdentity_2 _ f₂ Y ⟨⟨⟨finiteTypeEqSpec.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans e4, fun i => (d2 i).trans e4, bot_le⟩,
    matrixInProof_221 constantCoeffEqAdd a7⟩ (𝔥, U) _ ((mapDomainEqDegree _ _).2 t₀) ⟨OptimalSubvarieties.prodLeDegree mulBoundFt (by omega), logDetGt⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((mapDomainEqDegree _ _).2 t₀)).2
  have valueEqZero_22 : PureShimuraBounds.subringInProof M Y := ⟨lv.1, maxLeMaxRightMap, by omega⟩
  have sD := castLeMatrix mulBoundInProof.1 (show R ≤ Y by omega)
  have hSaIdentity := castLeMatrix sa'.1 (show R ≤ Y by omega)
  have toNNRealInProof := castLeMatrix constantCoeffEqAdd.1 a7
  obtain ⟨α, k1Impl, k2Impl, k3⟩ := continuousLinearMapProj (fun i => e (.inl i)) y (fun u h => (oneLtLog valuationLtOne_3 h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := uEqElimBound e u
    obtain ⟨_, _, rfl⟩ := uEqElimBound e v
    rw [elimBoundIdentity_2 valuationLtOne_3, elimBoundEqX, elimBoundEqX, elimBoundEqX]
  obtain ⟨α', k1', matrixIdentity_41, hK1InProof_5⟩ := continuousLinearMapProj (fun i => e (.inr i)) y (fun u h => (oneLtLog valuationLtOne_3 h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := uEqElimBound e u
    obtain ⟨_, _, rfl⟩ := uEqElimBound e v
    rw [elimBoundIdentity_2 valuationLtOne_3, elimBoundIdentity, elimBoundIdentity, elimBoundIdentity]
  have submonoidInProof := pxImpl.nm.grImpl _ _ α 0 M M Y toNNRealInProof sD valueEqZero_22 valueEqZero_22 k1Impl (fun _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) y)) k2Impl
  have G2 := pxImpl.nm.grImpl _ _ α' 0 M M Y toNNRealInProof hSaIdentity valueEqZero_22 valueEqZero_22 k1' (fun _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) y)) matrixIdentity_41
  simp only [k3, hK1InProof_5] at submonoidInProof G2
  have u1 := (MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (by omega) Y).trans (grImpl.le Y)
  have := prodIdentity_79 (le_trans y rangeInclusionDep.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => onBaseInProof.α i k) ⟨(cardBound_4 y (by omega) (by omega) valueEqZero_22.2.2).trans u1,
    (cardBound_4 y (by omega) (by omega) valueEqZero_22.2.2).trans u1, finiteTypeEqSpec.2.1.trans (by omega), ft'.2.1.trans (by omega), (pxImpl.nm.nm _ M Y sD valueEqZero_22).r,
    (pxImpl.nm.nm _ M Y hSaIdentity valueEqZero_22).r, (pxImpl.nm.nm _ M Y toNNRealInProof valueEqZero_22).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((finiteTypeEqSpec.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H submonoidInProof G2
  exact containsSpecialLinearInlIdentity this fin (aevalIffArithmeticAction x valuationLtOne_3 maxLeMaxRightMap 𝒟 onBaseInProof submoduleInProof_8 andInProof_2 hπ injectiveIdentity ((S.C _).base M lv.1 maxLeMaxRightMap).1 ((S.C _).base M lv.1 maxLeMaxRightMap).1
    ((S.C _).base M lv.1 maxLeMaxRightMap).1 mapDomainEqDegree w hLowIff)

end MixedShimura.T
