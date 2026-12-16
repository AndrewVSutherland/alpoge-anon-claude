import P.MixedShimuraVarieties.MixedSiegelBounds.IsDomainFiniteTypeCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds MixedSiegelBounds.BaseSubalgebraCondition
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe rBound cardLeMinpoly integralBoundEqMin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem submoduleMatrixSubring_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (subringInProof_18 : ValuationConditionDifferentiableOn) (go : SubringSubCondition_2) (sp : IsDomainFiniteTypeCondition) (z : SubringConditionCondition) : SubMembershipSubgroupCondition_2 := by
  intro g r M hM hd Γ h1 hN V cVImpl
  classical
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  have lv := intCard hM hd
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have valuationLtOne := (go g M addLePow_2).good
  have submoduleInProof_8 := b.extInProof_2 g r M _ _ valuationLtOne
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := b.conjInProof_5 g r M _ _ valuationLtOne
  obtain ⟨D, e, d1, d2⟩ := matrixGt_7 l.extInProof_3 submoduleInProof_8 md'
  obtain ⟨polynomialEqMvPolynomial, supportEqUpdate⟩ := closedIdentity_3 G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.conjInProof_21 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_5 b.conjInProof_4 subringInProof_18 valuationLtOne hM
    dvd_rfl D (sp g M addLePow_2 r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, supportEqUpdate⟩ := supportEqUpdate V cVImpl
  obtain ⟨e1, e2⟩ := dimIdentity_12 polynomialEqMvPolynomial D.subMembershipSubalgebra
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (MixedSiegelBounds.xiImpl M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [toCIdentity_2] using h P ⟨⟨j, p1⟩, by simpa only [toCIdentity_2] using x⟩
  rintro δ Dg matrixInProof_38 h0 ⟨K, _, 𝒢, k1Impl, k2Impl, eVImpl⟩
  obtain ⟨ω, ⟨n1, n2Impl, toNNRealSubmodule⟩, w1Impl, w2Impl, submoduleExpSym⟩ := matrixLeDim z lv D e d1 d2 h0 k1Impl k2Impl
    (Z := up (detEqUniv g r) (co M) (aevalEqPolynomial_2 (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [eVImpl]
      refine ⟨fun ⟨p, hp, mvPolynomialSubring⟩ P x => ?_, fun h => ⟨aevalEqPolynomial_2 (M : ℚ) T, ⟨(H.pullIdentity_8 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (k2Impl P x).1
        exact aevalEqZero_26 y mvPolynomialSubring (toCIdentity_2 M p ▸ hp.2 P x)
      · rwa [toCIdentity_2, tIdentity_3 (inv_mul_cancel₀ n)]
      · rw [tIdentity_3 (inv_mul_cancel₀ n)]; exact oneNeZeroOneSmul _)
  rw [e2] at w1Impl w2Impl submoduleExpSym
  have sub : {W | OptimalSubvarieties.Optimal (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) V W} ⊆ (fun W' => isGaloisLeFinrank (ArithmeticActionSubgroupCondition Γ)
      {p ∈ detEqUniv g r | aevalEqPolynomial_2 (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supportEqUpdate W o; ⟨W', x, y.symm⟩
  refine ⟨(w1Impl.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w1Impl.image _)).trans (Set.ncard_image_le w1Impl)).trans w2Impl) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, powBoundInProof_2⟩, powBoundInProof_8⟩ := supportEqUpdate W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, p3Impl, primrecGtPair⟩ := mulNeIsHomogeneous (x := fun T => co M T ∘ c) (w1Impl.subset (Set.sep_subset _ fun W' =>
      F.dim (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W' = OptimalSubvarieties.dim (detEqUniv g r) (zilberPinkConjectureEqForms Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w1Impl).trans w2Impl) fun W' h => by
        have := (submoduleExpSym W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) n2Impl, p2, p3Impl, fun T t => ?_⟩
    obtain ⟨W', y1Impl, y2, hRLeY⟩ := powBoundInProof_8 T t
    rw [toCIdentity_2]; exact primrecGtPair _ ⟨W', ⟨y1Impl, hRLeY⟩, y2⟩
  · obtain ⟨_, y1Impl, 𝔥, T, y2, hRLeY, rfl⟩ := (submoduleExpSym W' x1).2
    obtain ⟨lieInProof_140, maxInProof, ofRealInv⟩ := submoduleSubmoduleIdentity_8 H l.extInProof_3 l.conjInProof_21 M y2
    refine ⟨_, powBoundInProof_2 _ ⟨lieInProof_140, _, maxInProof, ofRealInv⟩ ?_, hrestInProof G l hM Γ y2 hRLeY toNNRealSubmodule⟩
    rw [subgroupIdentity_3 H submoduleInProof_8 (by rintro _ ⟨T, t, rfl⟩; rw [tIdentity_3 (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [tIdentity_3 (inv_mul_cancel₀ n), Set.image_id'] using y1Impl
end OptimalSubvarieties.JacobiForms
