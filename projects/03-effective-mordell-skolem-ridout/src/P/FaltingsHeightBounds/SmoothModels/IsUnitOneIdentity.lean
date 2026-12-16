import P.FaltingsHeightBounds.SmoothModels.Points
import P.FaltingsHeightBounds.SmoothModels.SmoothModelBaseChange
import P.FaltingsHeightBounds.SmoothModels.WeierstrassCurveProjective
import P.FaltingsHeightBounds.SmoothModels.AlgebraicNumbers
import P.FaltingsHeightBounds.SmoothModels.ArithmeticAbelianHeights
import P.FaltingsHeightBounds.SmoothModels.HaveIBaseChange
import P.FaltingsHeightBounds.SmoothModels.NeronPoints
import P.FaltingsHeightBounds.SemiabelianReduction.Coord
import P.FaltingsHeightBounds.SmoothModels.IntermediateFieldAlgebraicClosure3

noncomputable section
namespace Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
open CategoryTheory Limits AlgebraicGeometry NumberField Neron Dual SmoothPlaces AlgebraicNumberSetting AllData ChartsAndUniformization MvPolynomial ExplicitAbelianVarieties

theorem spaceInProof_11 {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (comapIffValuation a).Δ)
    (M : IdealMvPolynomialSpaceProjData (Ideal.span {(comapIffValuation a).polynomial})) : StrictDerivationCondition M.space.hom := by
  have := M.proper
  refine isFractionRingInjective_3 _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (neronPoints O _ _ 3 M (NumberFieldWeierstrassCurveCondition_52.polynomialIsHomogeneous _)).1 _ Q
  have statement_eq_proof_type : ∀ e y, AlgebraMapHahnSeriesCondition M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := statement_eq_proof_type e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := localizationEqIdeal r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := exists_liftImpl g (M.chartImpl k) w
    have h' : AlgebraMapHahnSeriesCondition M Q ((c.toRingHom.comp α).comp ((M.pNeTotalDegree k).comp C)) fun i => c (α (M.pNeTotalDegree k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, specIdentity_6], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [statement_eq_proof_type _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.pNeTotalDegree k (X i)), k, t, (congrArg α (M.hOneIdentity_7 k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.chartImpl k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, specIdentity_6], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem inlMemInr {K : Type} [Field K] {A B : AbelianVariety K} {smoothModel_2 : SmoothModel A (𝓞 K)} {smoothModel_3 : SmoothModel B (𝓞 K)}
    (pAImpl : StrictDerivationCondition smoothModel_2.hom) (pB : StrictDerivationCondition smoothModel_3.hom) : ∃ 𝒩 : SmoothModel (NumberFieldAbelianVarietyCondition_11.inlMemInr A B) (𝓞 K), StrictDerivationCondition 𝒩.hom := by
  have := smoothModel_2.smooth
  have := smoothModel_3.smooth
  have := smoothModel_2.separated
  have := smoothModel_3.separated
  have := smoothModel_2.quasiCompact
  have := smoothModel_3.quasiCompact
  have hToOverEqSpecIdentity : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = smoothModel_2.generic ≫ smoothModel_2.hom :=
    smoothModel_2.isPullback.w.symm
  have hToOverEqSpecIdentity_2 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = smoothModel_3.generic ≫ smoothModel_3.hom :=
    smoothModel_3.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ smoothModel_3.generic) (pullback.fst A.toOver.hom B.toOver.hom)
      smoothModel_3.hom (smoothModel_2.generic ≫ smoothModel_2.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz smoothModel_3.isPullback
    rwa [hToOverEqSpecIdentity] at this
  have top : IsPullback (pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst smoothModel_2.hom smoothModel_3.hom) smoothModel_2.generic :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2 ≫ pullback.snd smoothModel_2.hom smoothModel_3.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ smoothModel_3.generic from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback smoothModel_2.hom smoothModel_3.hom).flip
  exact ⟨{ left := pullback smoothModel_2.hom smoothModel_3.hom
           hom := pullback.fst smoothModel_2.hom smoothModel_3.hom ≫ smoothModel_2.hom
           smooth := inferInstance
           separated := inferInstance
           quasiCompact := inferInstance
           generic := pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2
           isPullback := top.paste_vert smoothModel_2.isPullback }, pAImpl.inlMemInr pB⟩

open ArithmeticAbelianHeightsCondition_70 in
theorem isUnitOneIdentity : IntermediateFieldAlgebraicClosure_31 := by
  intro g
  have hΔ : IsUnit weierstrassCurveProjective_2.Δ := by rw [oneIdentity_97]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := haveIBaseChange intermediateFieldAdjoin_16 weierstrassCurveProjective
  obtain ⟨M, j, smImpl, -, pb, -⟩ := arithmeticAbelianHeights_147 intermediateFieldAdjoin_16 weierstrassCurveProjective_2 E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : AbelianVariety intermediateFieldAdjoin_16) (𝒩 : SmoothModel A (𝓞 intermediateFieldAdjoin_16)),
      A.dim = g ∧ StrictDerivationCondition 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, smoothModelAbelianVariety _ _, NumberFieldAbelianVarietyCondition_11.neronEqZero, categoryCompId⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨subringInProof_515, h'⟩ := inlMemInr (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (smoothModel_3 := ⟨M.space.left, M.space.hom, smImpl,
        inferInstance, inferInstance, j, pb⟩) h (spaceInProof_11 (a := isIntegralOfPow) hΔ M)
      exact ⟨_, subringInProof_515, (NumberFieldAbelianVarietyCondition_11.dimIdentity_10 _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨intermediateFieldAdjoin_16, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := NumberFieldAbelianVarietyCondition_13.existsFunctionFieldBaseChange a A
  exact ⟨_, ψ, NumberFieldAbelianVarietyCondition_13.smoothModelBaseChange a 𝒩, hψ, h.heightConjectureIffRoot_3 (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (NumberFieldAbelianVarietyCondition_13.smoothModelBaseChange a 𝒩).isPullback.w⟩

end Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
