import P.MixedShimuraVarieties.JacobiForms.EvalEqSuccAbove
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.MixedShimuraVarieties.DatumProducts.AddIffAddCases

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity AlgebraicNumbersImpl)
open OptimalSubvarieties (boundedDegreeMembership detEqUniv co detNeAlgebraMap)
open OptimalSubvarieties.C (invNeZeroSmulSmul)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (injectiveIdentity : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include injectiveIdentity hu
theorem injectiveIdentitySmulApply (h : IdealIndRenameBindData (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : IdealIndRenameBindData a a' := by
  obtain ⟨s, -, e⟩ := invNeZeroSmulSmul h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := injectiveIdentity k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact invNeZeroSmulSmul ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem kMembership_12 {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := injectiveIdentity i
  obtain ⟨j, rfl, w⟩ := injectiveIdentity j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ fixedFieldMemIcc M {p})
include a 𝒟 m h in
theorem inrBound {T} (t : T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p.1) : ∃ w ∈ fixedFieldMemIcc M {((T, p.2) : B.P r)}, w.1 ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) z.1 ∧ B.filterInProof_4 w = B.filterInProof_4 z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := OptimalSubvarieties.baseVarInProof_2 a.l u
  have w := ((OptimalSubvarieties.traceDivisibility a.G a.l i ((a.l.extInProof_20 g r _ ((a.l.extInProof_10 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule a.l 𝒟.symm (OptimalSubvarieties.arithmeticActionMembership a.G a.l i m.1)).le w
  refine congrArg (fun τ => degreeOfEqMinpoly B.e (B.π τ) _) (show OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.arithmeticActionImpl γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6]
include a x b m h in
theorem zMembership_16 : z ∈ B.X r ∧ IdealIndRenameBindData (intermediateFieldIdentity 𝒟.θ θ p) (intermediateFieldIdentity 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := TorCondition.aevalMemO (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l u) m.1, d⟩, mulNeZeroMulMulMulCommMap (𝒟.coeffMembershipIdentity_2 a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem continuousOnGt_2 (i) : ContinuousOn (fun p => intermediateFieldIdentity 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (OptimalSubvarieties.C.matrixGt_41 a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.differentiableMulVecLin _).2.1 _ (b.differentiableAtGtTop i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem monoDepGt_5 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (commuteRefl : ValuationConditionClosureCondition) (mapDomainEqDegree : MeasurableSpaceMeasureCondition) : InfinitePlaceSubfieldCondition := by
  refine fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 (g + g)) (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.conjInProof_8 (g + g))
    (OptimalSubvarieties.PrimesPminLogPminData.depGt (al (g + g)) (fderivGt (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, fderivGtValuationBound, hg₂⟩, mu, al, fderivGt⟩ maxLeMaxRightMap r 𝔲 subInProof_188 𝒟 onBaseInProof B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 finiteSet K p₂ b b' le cm valuationBound_23 hLowIff
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ fixedFieldMemIcc M {p.1}, ∃ z' ∈ fixedFieldMemIcc M {p.2}, KeepKeepData B B' e₂ 𝔥 G z z'} = W
  have maxInProof_2 : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ fixedFieldMemIcc M {p.1}, ∃ z' ∈ fixedFieldMemIcc M {p.2}, KeepKeepData B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have toSubringMembership : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((maxInProof_2 p).1 h).1
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒮 hg
  have andInProof_2 := a.b.extInProof_2 _ (r + r) M c₂ fderivGtValuationBound hg₂
  obtain ⟨π₁, π₂, hπ, injectiveIdentity⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, valuationLtOne_3⟩ : ∃ (B₂ : SubmoduleFinAttributeCandData (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), SubgroupZModCondition_2 e :=
    let ⟨D, e, valuationLtOne_3⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.spanIdentity_13 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, valuationLtOne_3⟩
  obtain ⟨-, _, mapDomainEqDegree⟩ := mapDomainEqDegree g r B B' B₂ e E₂ e₂ valuationLtOne_3 p₂
  obtain ⟨U, -, mapDomainEqDegree⟩ := mapDomainEqDegree G
  replace mapDomainEqDegree := mapDomainEqDegree 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (boundedDegreeMembership p.1.1 p.2.1, degreeOfEqMinpoly e p.1.2 p.2.2)
  have idealMvPowerSeries_5 : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.lieCondition g r g r).1 _ _).1 (valuationLtOne_3.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, IntegralIdentityLogCondition (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ KeepKeepData B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := hLowIff Z h.1
    obtain ⟨w, w', rfl⟩ := uEqElimBound e w
    have t := (mapDomainEqDegree (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (maxInProof_2 _).2 ⟨(idealMvPowerSeries_5 ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.prodIdentity_2.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (OptimalSubvarieties.arithmeticActionEqEval _).symm (TorCondition.arithmeticActionEqEval _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (OptimalSubvarieties.arithmeticActionEqEval _).symm (TorCondition.arithmeticActionEqEval _).symm⟩, t⟩, rfl, t⟩
  have subringInProof_20 : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => injectiveIdentity k (none, u) (.inr rfl)
  have s2 := fun u k => (injectiveIdentity (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 h.1.1
  have n2Impl := fun p (h : p ∈ B.X r ×ˢ B'.X r) => OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 h.2.1
  have toNNRealSubmodule := fun p (h : p ∈ B.X r ×ˢ B'.X r) => valueNeZero_49 (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : ClosedImpl (B.X r ×ˢ B'.X r) (isHomogeneousIdentity fun p => evalEqSuccAbove (intermediateFieldIdentity 𝒟.θ θ p.1) (intermediateFieldIdentity onBaseInProof.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact closedIffMvPolynomial.2 ⟨toSubringMembership, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, valuationBound_151, -, t₀⟩ := (maxInProof_2 _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((mapDomainEqDegree _ _).2 t₀)
    obtain ⟨andInProof⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, hBaseInProof_4, b₂⟩ := x.base B₂.D M m0 maxLeMaxRightMap
    have c0 := ((((fderivGt _ _ andInProof maxLeMaxRightMap B₂ _ Θ hBaseInProof_4 b₂).2.1 ⊤).1 _).1 (al _ _ andInProof maxLeMaxRightMap B₂ _ Θ hBaseInProof_4 b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : ClosedImpl (B.X r ×ˢ B'.X r) (isHomogeneousIdentity fun p => evalEqSuccAbove (Θ (elimBound_2 e p.1.2 p.2.2)) (evalEqSuccAbove (co M p.1.1) (co M p.2.1))) W :=
      supportEqAlgebraMap c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) toSubringMembership fun p h => ⟨(idealMvPowerSeries_5 p).2 h, fun i => by
        rw [SubmoduleFinAttributeCandData.intermediateFieldIdentity, subringInProof_20 p h, mul_comm]; rfl, (maxInProof_2 p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := closedGt x valuationLtOne_3 maxLeMaxRightMap b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, valueNeZero_49 (n1 p h) (n2Impl p h)⟩) c1
      have c3Impl := algebraMapIdentity_4 a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, valueNeZero_49 (n2Impl p h) (toNNRealSubmodule p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (maxInProof_2 p).1 h
        obtain ⟨w, k, k1Impl, k2Impl⟩ := inrBound a 𝒟 m.1 u t
        obtain ⟨_, _, q, k3⟩ := hLowIff _ v.1
        obtain ⟨rfl, rfl⟩ := OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.sIdentity_15 q
        exact ⟨((T, p.1.2), p.2), (maxInProof_2 _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          k3 _ k1Impl _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ (zMembership_16 a x onBaseInProof b' m.2 u').1.1), k2Impl ▸ v.2⟩, rfl, rfl⟩)
        (closedInProof_4 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [evalEqSuccAbove]; ring)
      have ofNatCond := algebraMapIdentity_4 a.l a.b.hB1 onBaseInProof (·.2.1) (fun p h => ⟨h.2.1, valueNeZero_49 (b := evalEqSuccAbove _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (toNNRealSubmodule p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (maxInProof_2 p).1 h
        obtain ⟨w, k, k1Impl, k2Impl⟩ := inrBound a onBaseInProof m.2 u' t
        obtain ⟨_, _, q, k3⟩ := hLowIff _ v.1
        obtain ⟨rfl, rfl⟩ := OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.sIdentity_15 q
        exact ⟨(p.1, (T, p.2.2)), (maxInProof_2 _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          k3 _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ (zMembership_16 a x 𝒟 b m.1 u).1.1) _ k1Impl, k2Impl ▸ v.2⟩, rfl, rfl⟩)
        (closedInProof_4 c3Impl (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [evalEqSuccAbove]; ring)
      exact closedInProof_4 ofNatCond (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [evalEqSuccAbove, SubmoduleFinAttributeCandData.intermediateFieldIdentity]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(zMembership_16 a x 𝒟 b h.1 u).1, (zMembership_16 a x onBaseInProof b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := invNeZeroSmulSmul (mulNeZeroMulMulMulCommMap (((submoduleInProof_8.mem γ).1 u).2 _ h.1.1) (((submoduleInProof_8.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := andInProof_2.sep _ ((idealMvPowerSeries_5 _).2 m).1 _ ((idealMvPowerSeries_5 p).2 h).1 (by
        rw [subringInProof_20 _ m, subringInProof_20 p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((subMembershipIff_2 valuationLtOne_3 x.lv maxLeMaxRightMap _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((mapDomainEqDegree _ _).2 t), Prod.ext k' ?_⟩
      change elimBound_2 e _ _ = arithmeticAction _ (elimBound_2 e (arithmeticAction δ _) (arithmeticAction δ' _))
      rw [← arithmeticActionEqElimBound, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := toSubringMembership m
      have pa := invNeZeroSmulSmul (((andInProof_2.mem β).1 k).2 _ ((idealMvPowerSeries_5 z).2 m).1)
      rw [← show (J p).1 = SiegelModularVarieties.arithmeticActionImpl β.1 (J z).1 from congrArg Prod.fst q, subringInProof_20 p h, subringInProof_20 z m] at pa
      obtain ⟨u, hu⟩ := (submoduleInProof_8.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (submoduleInProof_8.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := submoduleInProof_8.sep _ h.1.1 _ m.1.1 (injectiveIdentitySmulApply (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := submoduleInProof_8.sep _ h.2.1 _ m.2.1 (injectiveIdentitySmulApply (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (n2Impl p h))
      obtain ⟨α, f, α', f', d⟩ := (subMembershipIff_2 valuationLtOne_3 x.lv maxLeMaxRightMap _).1 (inv_mem v)
      have d2 : elimBound_2 e z.1.2 z.2.2 = elimBound_2 e (arithmeticAction α p.1.2) (arithmeticAction α' p.2.2) := by
        rw [← arithmeticActionEqElimBound, ← d, show elimBound_2 e p.1.2 p.2.2 = arithmeticAction δ (J z).2 from congrArg Prod.snd q, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel,
          TorCondition.arithmeticActionEqEval]; rfl
      obtain ⟨d3, mulLePow⟩ := (elimBoundIff_2 _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' mulLePow⟩, t'⟩
  obtain ⟨k1Impl, k2Impl⟩ := a.G.f.subgroupInProof_21 _ _ (B.X r ×ˢ B'.X r) fun p => evalEqSuccAbove (intermediateFieldIdentity 𝒟.θ θ p.1) (intermediateFieldIdentity onBaseInProof.θ θ' p.2)
  refine (k1Impl W cl).2.1 K (k2Impl K W {p ∈ W | ∀ i j, evalEqSuccAbove (intermediateFieldIdentity 𝒟.θ θ p.1) (intermediateFieldIdentity onBaseInProof.θ θ' p.2) i / evalEqSuccAbove (intermediateFieldIdentity 𝒟.θ θ p.1) (intermediateFieldIdentity onBaseInProof.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨valueNeZero_49 (valueNeZero_49 (𝒟.model.ne _ (toSubringMembership h.1).1.1) (b.model.ne _ (toSubringMembership h.1).1.2))
      (valueNeZero_49 (onBaseInProof.model.ne _ (toSubringMembership h.1).2.1) (b'.model.ne _ (toSubringMembership h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (maxInProof_2 p).1 h
  obtain ⟨m1, q1Impl⟩ := zMembership_16 a x 𝒟 b m.1 u
  obtain ⟨prodEqMul, q2Impl⟩ := zMembership_16 a x onBaseInProof b' m.2 u'
  refine (OptimalSubvarieties.evalIff_2 hf (b := (z, z')) (mulNeZeroMulMulMulCommMap q1Impl q2Impl)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (OptimalSubvarieties.elimBoxEq g r g r ∘ .inl) (OptimalSubvarieties.elimBoxEq g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (OptimalSubvarieties.elimBoxEq g r g r ∘ .inr) (OptimalSubvarieties.elimBoxEq g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, boundedDegreeMembership]) (elimBoundEqX _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, boundedDegreeMembership]) (elimBoundIdentity _ _))
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.degreeEqN 𝒟
  obtain ⟨N', hN'⟩ := OptimalSubvarieties.C.degreeEqN onBaseInProof
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((continuousOnGt_2 a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((continuousOnGt_2 a x onBaseInProof b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, prodEqMul⟩)).mono fun _ h => toSubringMembership h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (commuteRefl _ _ B₂ M c₂ fderivGtValuationBound hg₂ _ _ ((mapDomainEqDegree _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((mapDomainEqDegree _ _).2 t)).2 Z).1 h.1)
  have j := toSubringMembership i
  obtain ⟨c1, c2⟩ := (ShimuraDatumOperations.iffForallAndAndAndAndComm valuationLtOne_3).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [subringInProof_20 w j] at q
  obtain ⟨v, hvImpl⟩ := (submoduleInProof_8.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (submoduleInProof_8.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, kMembership_6 (kMembership_6 (fun _ _ => OptimalSubvarieties.C.kMembership_5 hN (n1 w j) (kMembership_12 (s1 v') hv' q) _ _) (cm _ c1))
    (kMembership_6 (fun _ _ => OptimalSubvarieties.C.kMembership_5 hN' (n2Impl w j) (kMembership_12 (s2 v) hvImpl (by simpa only [mul_comm] using q)) _ _) (valuationBound_23 _ c2))⟩
end MixedShimura.T
