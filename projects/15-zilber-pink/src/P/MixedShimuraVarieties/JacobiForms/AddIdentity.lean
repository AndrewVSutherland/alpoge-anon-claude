import P.MixedShimuraVarieties.JacobiForms.OfRealIdentity
import P.MixedShimuraVarieties.JacobiForms.OrderReductionHypotheses
import P.MixedShimuraVarieties.MixedCaseAssembly.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem addEqInlIdentity (l : submoduleFrame) (b1Impl : B1Impl) {T : Pt (g + (n + 1))} (hT : T ∈ detEqUniv g (n + 1)) (t : ℂ) (k : elimAddCases g (n + 1) M) :
    co M (T + ofRealIdentity_6 g n t) k = ex ((inlIdentity k.1 0 : ℂ) * (t * inlIdentity k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := distBoundEqMorGt l hT (singleSubalgebra (n := n) t)
  rw [ofRealIdentity_6, (((b1Impl g _).1 _ c1).2.2.2 M k).1, (((b1Impl g _).1 _ hT).2.2.2 M k).1, c2, c3Impl, ofNatCond, add_mulVec, dotProduct_add,
    add_div, addEqMul_22, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem submoduleSubmoduleIffAdd (l : submoduleFrame) {T T' : Pt (g + (n + 1))} (hT : T ∈ detEqUniv g (n + 1)) :
    T' ∈ submoduleSubmodule (detNeAlgebraMap g (subInProof_14 n)) T ↔ ∃ t, T' = T + ofRealIdentity_6 g n t := by
  rw [(((l.extInProof_3 g _).2.2 T hT).2.2.2.2.2 _ isSymmInProof_7).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := submoduleMatrixIffSingle.1 a; ⟨t, by rw [b, ofRealIdentity_6, e]⟩, fun ⟨t, e⟩ => ⟨_, submoduleMatrixIffSingle.2 ⟨t, rfl⟩, e⟩⟩
theorem analyticOnNhdGtUniv (l : submoduleFrame) (b1Impl : B1Impl) {T : Pt (g + (n + 1))} (hT : T ∈ detEqUniv g (n + 1)) {f : Pt (g + (n + 1)) → ℂ}
    (hf : f ∈ F.isHomogeneousIdentity (co M)) : AnalyticOnNhd ℂ (fun t => f (T + ofRealIdentity_6 g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => analyticAtGtMvPolynomial_2 (fun i => ?_) P
  simp only [addEqInlIdentity l b1Impl hT, ex]
  fun_prop
theorem finrankEqOne_7 : Module.finrank ℚ (subInProof_14 n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯)
  {D : distLeAdd g (n + 1) M (subInProof_14 n)} {D₀ : distLeAdd g (n + 1) M ⊥}
include b hg in
theorem closedIffMvPolynomial {W : Set (Pt (g + (n + 1)))} : F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity W ↔
    F.ClosedImpl (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W ∧ ∀ T ∈ W, submoduleSubmodule (detNeAlgebraMap g (subInProof_14 n)) T ⊆ W := by
  have := ((b.conjInProof_4 g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem closedConditionEqDim_2 {W : Set (Pt (g + (n + 1)))} (h : F.Subvariety (detEqUniv g (n + 1)) D.isHomogeneousIdentity W) :
    F.Subvariety (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W ∧
      F.dim (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W = F.dim (detEqUniv g (n + 1)) D.isHomogeneousIdentity W + 1 := by
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  obtain ⟨c1, c2⟩ := (closedIffMvPolynomial b hg).1 h.1
  have core : ∀ Y, F.ClosedImpl (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) Y →
      F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity {T ∈ detEqUniv g (n + 1) | ∀ t, T + ofRealIdentity_6 g n t ∈ Y} := fun Y ratFunc_6 =>
    (closedIffMvPolynomial b hg).2 ⟨closedInProof_2 (fun _ h => h.1) fun T hT tNotMem => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => tNotMem ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := valueNeZero_41 (closedMembership (a := fun T => T + ofRealIdentity_6 g n t) (fun T h => addMembership_7 H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (addEqInlIdentity l b.hB1 h t)⟩) ratFunc_6) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (submoduleSubmoduleIffAdd l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [addIdentity_314 H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : Pt (g + (n + 1)), T + ofRealIdentity_6 g n 0 = T := fun T => by
    rw [ofRealIdentity_6, zero_smul, show distBound_6 g (0 : Pt (n + 1)) = 0 from (toFunDistBound g _).map_zero, add_zero]
  have mvPolynomialInProof_9 : F.Subvariety (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W := ⟨c1, h.2.1, fun Y Z ratFunc_6 matrixInProof_81 s => by
    refine (h.2.2 _ _ (core Y ratFunc_6) (core Z matrixInProof_81) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := computableGtSub c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, x2Impl, powBoundInProof_2⟩ := valueNeZero_41 ratFunc_6 (addMembership_7 H m t) ht
    obtain ⟨f', y1Impl, y2, hRLeY⟩ := valueNeZero_41 matrixInProof_81 (addMembership_7 H m u) hu
    exact ((analyticOnNhdGtUniv l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (analyticOnNhdGtUniv l b.hB1 m y1Impl) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((submoduleSubmoduleIffAdd l m).2 ⟨w, rfl⟩))).imp (x2Impl _) (y2 _))) isPreconnected_univ).elim
      (fun e => powBoundInProof_2 (e t trivial)) fun e => hRLeY (e u trivial)⟩
  refine ⟨mvPolynomialInProof_9, ?_⟩
  obtain ⟨⟨finiteSet, minpolyIdentity⟩, differentiableOnGtEval⟩ := b.conjInProof_5 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.subgroupInProof_21 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, k2Impl, k3, -, -, k6⟩ := subfieldSubsetK s
  have toXInProof : F.ClosedImpl (detEqUniv g (n + 1)) (F.mvPolynomialIsHomogeneous_3 D.θ K) W := closedInProof (Subfield.closure_le.2 k6) hs
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := (b.conjInProof_4 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binaryPolynomial _ _ _ _ _ minpolyIdentity).1 W K mvPolynomialInProof_9 (Set.countable_coe_iff.1 k3)
  have m := computableGtSub c1 p1
  have e1 : F.detLog (detEqUniv g (n + 1)) (co M) K p = W := (detLogIdentity ((q2Impl W).1 toXInProof).1 p1).antisymm p2
  have e2 : D.detLog K p = W := (detLogIdentity toXInProof p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (q1Impl hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (minpolyIdentity.ne p m)
  have e3Impl := (((G.f.binaryPolynomial _ _ _ _ _ minpolyIdentity).2 differentiableOnGtEval K k2Impl p m).2 c₀ h₀).2
  have e4 := (q3Impl p m).2.2.1 k2Impl
  have e5 := (q3Impl p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at e3Impl
  rw [e2] at e4
  rw [finrankEqOne_7] at e5
  rw [e4, ← e5]
  exact eq_of_forall_le_iff fun j => (e3Impl j).trans ((k.hRK _ _ K _ _ (minpolyIdentity.ne p m) (minpolyIdentity.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem isSymmPowBound {S : Set (Pt (g + (n + 1)))} (h : D₀.subMembershipSubalgebra S) {x : Pt (g + (n + 1))} (hx : x ∈ detEqUniv g (n + 1))
    (s : submoduleSubmodule (detNeAlgebraMap g (subInProof_14 n)) x ⊆ S) : D.subMembershipSubalgebra S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.extInProof_3 g _).2.2 x hx).2.2.2.2.2 _ isSymmInProof_7
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.conjInProof_9 g _ _ x nu
  obtain ⟨oneMemPow, powBoundInProof, oneBound, -, powBoundInProof_18⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.extInProof_28 g _ _ Dc Φ ((fun γ : submoduleAddSubmonoid (g + (n + 1)) => arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔥 T) '' (subgroupInProof_5 g (n + 1) M : Set _))
    oneMemPow (powBoundInProof.isConnected ⟨0, oneBound⟩) ch.analyticAtGtPolynomial ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := existsDerivation G γ 𝔥
      obtain ⟨z1Impl, -, z2Impl, -⟩ := (traceDivisibility G l (baseVarInProof_2 l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, z1Impl (a.inlEqMvPolynomial l), z2Impl⟩) (by rw [powBoundInProof_18]; exact fun _ h => h.1)
    ⟨0, oneBound, Filter.mem_of_superset (oneMemPow.mem_nhds oneBound) fun w hw => by
      obtain ⟨γ, hγ, T', x1, x2Impl⟩ := s (powBoundInProof_18 ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, x2Impl.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := existsDerivation G γ 𝔥
  obtain ⟨-, z1Impl, z2Impl, -⟩ := (traceDivisibility G l (baseVarInProof_2 l hγ) cl).2.2 _ a.1
  simp only [powBoundInProof_18, z2Impl] at y
  have axImpl := (z1Impl a).submoduleSubmoduleIff.1 (y (yMemSubmoduleSubmodule _ hx))
  rw [← (z1Impl a).matrixIdentity_28 axImpl] at y
  refine ⟨𝔥, T, a, (traceDivisibility G l (baseVarInProof_3 l (baseVarInProof_2 l hγ)) (derivationInProof_5 γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.extInProof_7 g _).2.2.1 _ A).1 hA
  have e1 := ((l.extInProof_12 g _ _ x nu).2.2.2.1 𝔩 (axImpl.inlEqMvPolynomial l)).2.2.1
  have e2 : evalEqCoeff (detNeAlgebraMap g (subInProof_14 n) ⊓ 𝔩) x = evalEqCoeff (detNeAlgebraMap g (subInProof_14 n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (minpolyIdentityBound_3 l nu (axImpl.inlEqMvPolynomial l) y)
  exact (l.extInProof_12 g _ 𝔩 x (axImpl.inlEqMvPolynomial l)).2.2.2.2 Y ((e2.ge.trans e1.le) (distBoundMembership_2 hY x)).2
include G l k b hg in
theorem addIdentity_336 (sp : D.Spec) (topIdentity_2 : F.ClosedConditionIsLeastCondition (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) D₀.subMembershipSubalgebra) {V W : Set (Pt (g + (n + 1)))}
    (cVImpl : F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity V) (o : F.Optimal (detEqUniv g (n + 1)) D.isHomogeneousIdentity D.subMembershipSubalgebra V W) :
    F.Optimal (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) D₀.subMembershipSubalgebra V W ∧ {S | D₀.subMembershipSubalgebra S ∧ W ⊆ S} = {S | D.subMembershipSubalgebra S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.subMembershipSubalgebra S ∧ W' ⊆ S} = {S | D.subMembershipSubalgebra S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => isSymmPowBound G l a (computableGtSub o.1.1 hx) ((((closedIffMvPolynomial b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (matrixBound_15 bot_le).trans u, e⟩⟩
  obtain ⟨⟨finiteSet, minpolyIdentity⟩, differentiableOnGtEval⟩ := b.conjInProof_5 g (n + 1) M c 𝒯 hg
  have no := (G.f.coeffX_2 _ _ _ _ _ minpolyIdentity).1
  obtain ⟨s1, s2⟩ := closedConditionEqDim_2 G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' w1Impl w2Impl submoduleExpSym => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.subgroupInProof_21 _ _ _ D.θ).1 V cVImpl).1
  obtain ⟨_, _, K, -, k2Impl, k3, -, -, k6⟩ := subfieldSubsetK s
  obtain ⟨q1Impl, q2Impl, -⟩ := (b.conjInProof_4 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binaryPolynomial _ _ _ _ _ minpolyIdentity).1 W' K w1Impl (Set.countable_coe_iff.1 k3)
  have y1Impl : W' ⊆ D.detLog K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (q1Impl hf)⟩
  have y2 := ((G.f.binaryPolynomial _ _ _ D.θ D.𝒯 D.model).2 (b.conjInProof_4 g _ M c 𝒯 hg _ D).1 K k2Impl p (computableGtSub w1Impl.1 p1)).1
  have hRLeY := o.2.2 _ y2 (w2Impl.trans_subset y1Impl) (detLogIdentity (closedInProof (Subfield.closure_le.2 k6) hs) (submoduleExpSym p1))
  obtain ⟨S, hS⟩ := topIdentity_2.2 W s1
  obtain ⟨S', hS'⟩ := topIdentity_2.2 W' w1Impl
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' w2Impl.subset] at a'
  have a'' : IsLeast {S | D.subMembershipSubalgebra S ∧ F.detLog (detEqUniv g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, detLogIdentity (closedInProof (algebraicClosureLeMvPolynomial K) (distLeAdd.closedAlgebraicNumbers G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, y1Impl.trans h.2⟩⟩
  have mvPolynomialInProof_9 := fun S h => (sp.sub S h).1
  have d1 := (closedConditionEqDim_2 G l k b hg (mvPolynomialInProof_9 S a.1.1)).2
  have d2 := (closedConditionEqDim_2 G l k b hg (mvPolynomialInProof_9 S' a'.1.1)).2
  have d3 := (closedConditionEqDim_2 G l k b hg y2).2
  have mulLePow := (G.f.submoduleMatrix_13 _ _ _ no).2.2.2.1 W' (F.detLog (detEqUniv g (n + 1)) D.θ K p) y1Impl
  unfold F.defect at hRLeY ⊢
  rw [OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim (D.noeth G).bdd mvPolynomialInProof_9 a, OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim (D.noeth G).bdd mvPolynomialInProof_9 a''] at hRLeY
  rw [OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim no.bdd topIdentity_2.1 hS, OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim no.bdd topIdentity_2.1 hS']
  omega
end OptimalSubvarieties.JacobiForms
