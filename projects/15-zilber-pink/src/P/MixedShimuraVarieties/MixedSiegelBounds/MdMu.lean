import P.MixedShimuraVarieties.MixedSiegelBounds.MuOfAssociativeAlgebra
import P.MixedShimuraVarieties.MixedSiegelBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds MixedSiegelBounds.BaseSubalgebraCondition
open OptimalSubvarieties.matrixInProof_45 (SubringAevalIdentityCondition PolynomialMonotoneCondition NcardUnivCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem submoduleMatrixSubring_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (subringInProof_18 : ValuationConditionDifferentiableOn) (go : SubringSubCondition_2) (sp : IsDomainFiniteTypeCondition) (z : SubringAevalIdentityCondition) : SubMembershipSubgroupCondition_3 := by
  intro g r M hM hd Γ h1 hN V cVImpl δ 𝒢 k2Impl eVImpl
  classical
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  have lv := intCard hM hd
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have valuationLtOne := (go g M addLePow_2).good
  have submoduleInProof_8 := b.extInProof_2 g r M _ _ valuationLtOne
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := b.conjInProof_5 g r M _ _ valuationLtOne
  obtain ⟨D, -⟩ := matrixGt_7 l.extInProof_3 submoduleInProof_8 md'
  obtain ⟨-, supportEqUpdate⟩ := closedIdentity_3 G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.conjInProof_21 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_5 b.conjInProof_4 subringInProof_18 valuationLtOne hM
    dvd_rfl D (sp g M addLePow_2 r ⊥ D) h1 hN
  obtain ⟨-, supportEqUpdate⟩ := supportEqUpdate V cVImpl
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, n2Impl, w1Impl, w2Impl, submoduleExpSym⟩ := z g M lv r δ (up (detEqUniv g r) (co M) (aevalEqPolynomial_2 (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨k2Impl P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [eVImpl]
      refine ⟨fun ⟨p, hp, mvPolynomialSubring⟩ P x => ?_, fun h => ⟨aevalEqPolynomial_2 (M : ℚ) T, ⟨(H.pullIdentity_8 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := k2Impl P x
        exact aevalEqZero_26 y mvPolynomialSubring (toCIdentity_2 M p ▸ hp.2 P x)
      · rwa [toCIdentity_2, tIdentity_3 (inv_mul_cancel₀ n)]
      · rw [tIdentity_3 (inv_mul_cancel₀ n)]; exact oneNeZeroOneSmul _⟩
  have sub : {W | OptimalSubvarieties.Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W} ⊆ (fun W' => isGaloisLeFinrank (ArithmeticActionSubgroupCondition Γ)
      {p ∈ detEqUniv g r | aevalEqPolynomial_2 (M : ℚ)⁻¹ p ∈ W'}) '' {W | NcardUnivCondition M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supportEqUpdate W o; ⟨W', x, y.symm⟩
  refine ⟨(w1Impl.image _).subset sub, ((Set.ncard_le_ncard sub (w1Impl.image _)).trans (Set.ncard_image_le w1Impl)).trans
    (w2Impl.trans ((Nat.le_mul_self ω).trans n2Impl)), fun W o c => ?_⟩
  obtain ⟨-, powBoundInProof_8⟩ := supportEqUpdate W o
  obtain ⟨j, P, p1, p2, p3Impl, primrecGtPair⟩ := mulNeIsHomogeneous (x := fun T => co M T ∘ c) (w1Impl.subset (Set.sep_subset _ fun W' =>
    F.dim (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W' = OptimalSubvarieties.dim (detEqUniv g r) (zilberPinkConjectureEqForms Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w1Impl).trans w2Impl) fun W' h => by
      have := submoduleExpSym W' h.1
      rw [matrixInProof_45.zilberPinkConjectureEqToL, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans n2Impl, p2, p3Impl, fun T t => ?_⟩
  obtain ⟨W', y1Impl, y2, hRLeY⟩ := powBoundInProof_8 T t
  rw [toCIdentity_2]; exact primrecGtPair _ ⟨W', ⟨y1Impl, hRLeY⟩, y2⟩

theorem ratFunc_34 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (subringInProof_18 : ValuationConditionDifferentiableOn) (go : SubringSubCondition_2) (sp : IsDomainFiniteTypeCondition) (mu' : SubringSubalgebraCondition_2) (z : SubringAevalIdentityCondition) :
    SubMembershipSubgroupCondition_5 := by
  intro g n M hM hd Γ hN V cVImpl δ 𝒢 k2Impl eVImpl
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  have generalPositionGt := surjectiveInProof_11 G.f.coeffX
  have us := filterPairIdentity G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.extInProof_23 l.conjInProof_9 l.extInProof_28 b.hB1 b.extInProof_2
  have lv := intCard hM hd
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have valuationLtOne := (go g M addLePow_2).good
  have submoduleInProof_8 := b.extInProof_2 g (n + 1) M _ _ valuationLtOne
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := b.conjInProof_5 g (n + 1) M _ _ valuationLtOne
  obtain ⟨D₀, -⟩ := matrixGt_7 l.extInProof_3 submoduleInProof_8 md'
  obtain ⟨D⟩ := mu' g M addLePow_2 (n + 1) (subInProof_14 n) isSymmInProof_7
  have s1 := sp g M addLePow_2 _ _ D
  obtain ⟨P, hP⟩ := (l.extInProof_10 g (n + 1)).2.1
  obtain ⟨polynomialEqMvPolynomial, -⟩ := closedIdentity_3 G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.conjInProof_21 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_5 b.conjInProof_4 subringInProof_18 valuationLtOne hM
    dvd_rfl D₀ (sp g M addLePow_2 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have topIdentity_2 := (dimInProof_14 polynomialEqMvPolynomial D₀.subMembershipSubalgebra).2.1 (G.f.subIff_5 _ _ _ _ _ _ _ _ _ D₀.model (sp g M addLePow_2 _ _ D₀)).1
  obtain ⟨c1, supportEqUpdate⟩ := aevalIdentityInclusion H generalPositionGt l.extInProof_3 G.f l.extInProof_20 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_4 subringInProof_18 us
    (divisorsImageSubgroup H G.f.conjInProof_15 G.f.conjInProof_27 l.extInProof_3 b.hB1 b.extInProof_2 generalPositionGt) valuationLtOne hM dvd_rfl D s1 hN V cVImpl
  obtain ⟨-, 𝔶, PrimrecPrimrecRelCondition, v1, v2, v3, -⟩ := us g n M _ _ valuationLtOne D
  have sY : D.subMembershipSubalgebra (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (aevalIdentity_23 g n)) := ⟨𝔶, PrimrecPrimrecRelCondition, v1, v2, v3⟩
  have smImpl := fun p (h : p ∈ aevalIdentity_23 g n) => (addEqP H generalPositionGt h).1
  have c2 := closedInProof_3 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity W → ∀ p ∈ aevalIdentity_23 g n, ∀ t, mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t ∈ W ↔ mvPolynomialPolynomial_3 p ∈ W :=
    fun W c p hp t => ackMembershipMembership c (smImpl p hp) (addMembership_7 H (smImpl p hp) t)
      ((subgroupIff H l.extInProof_3 D (smImpl p hp) (addMembership_7 H (smImpl p hp) t)).2 ⟨1, one_mem _, t, (arithmeticActionEqEval _).symm⟩)
  simp only [MvPolynomialIsHomogeneousCondition_35, matrixConsEqAdd] at eVImpl ⊢
  have am : ∀ (x : elimAddCases g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ aevalEqZero x β = aevalEqZero x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, aevalEqZero]
  have k3 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', DegreeAevalIdentityCondition g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (k2Impl Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, n2Impl, w1Impl, w2Impl, submoduleExpSym⟩ := z g M lv (n + 1) (δ + n + 1) (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 V)
   ⟨_, fun Q x => ⟨k3 Q x, fun _ => trivial⟩, by
    rw [liftIdentity_7 H generalPositionGt l.extInProof_3 submoduleInProof_8 D (computableGtSub cVImpl)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := addMembership_7 H (smImpl p (computableGtSub cVImpl hp)) t
      refine ⟨H.aevalMemO ((submoduleInProof_8.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := k3 Q h
      refine aevalEqZero_26 y (((submoduleInProof_8.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(eVImpl p (computableGtSub cVImpl hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (computableGtSub cVImpl hp) t)]
    · obtain ⟨p, hp, t, x⟩ := addIdentity_265 H generalPositionGt b.hB1 h.1 (submoduleInProof_8.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := submoduleInProof_8.sep _ (addMembership_7 H (smImpl p hp) t) T h.1 (x ▸ oneNeZeroOneSmul _)
      exact ⟨γ, a, _, ⟨p, (eVImpl p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at n2Impl
  have of := fun W => addIdentity_336 G l k b valuationLtOne s1 topIdentity_2 c2 (W := W)
  have sub : {W | OptimalSubvarieties.Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W} ⊆ (fun W' => isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ)
      {p ∈ aevalIdentity_23 g n | mvPolynomialPolynomial_3 p ∈ W'}) '' {W | NcardUnivCondition M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supportEqUpdate W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w1Impl.image _).subset sub, ((Set.ncard_le_ncard sub (w1Impl.image _)).trans (Set.ncard_image_le w1Impl)).trans
    (w2Impl.trans ((Nat.le_mul_self ω).trans n2Impl)), fun W o c => ?_⟩
  obtain ⟨-, powBoundInProof_8⟩ := supportEqUpdate W o
  obtain ⟨j, Q, p1, p2, p3Impl, primrecGtPair⟩ := mulNeIsHomogeneous (x := fun T => co M T ∘ c) (w1Impl.subset (Set.sep_subset _ fun W' =>
    F.dim (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W' = OptimalSubvarieties.dim (aevalIdentity_23 g n) (fromRowsInProof Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w1Impl).trans w2Impl) fun W' h => by
      have := submoduleExpSym W' h.1
      rw [matrixInProof_45.zilberPinkConjectureEqToL, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans n2Impl, p2, p3Impl, fun p hp t => ?_⟩
  obtain ⟨W', y1Impl, y2, hRLeY⟩ := powBoundInProof_8 p hp
  exact primrecGtPair _ ⟨W', ⟨(of W' y1Impl).1, (closedConditionEqDim_2 G l k b valuationLtOne y1Impl.1).2.trans (congrArg (· + 1) hRLeY)⟩,
    (st W' y1Impl.1.1 p (computableGtSub o.1.1 hp) t).2 y2⟩

theorem pass (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) : PolynomialMonotoneCondition := fun subringInProof_18 go al mu' z =>
  have sp : IsDomainFiniteTypeCondition := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨submoduleMatrixSubring_3 G l k b subringInProof_18 go sp z, ratFunc_34 G l k b subringInProof_18 go sp mu' z⟩
end OptimalSubvarieties.JacobiForms
