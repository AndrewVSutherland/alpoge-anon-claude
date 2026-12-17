import P.FaltingsHeightBounds.SmoothModels.IsUnitOneIdentity
import P.FaltingsHeightBounds.SemiabelianReduction.ClosedSubMatrixActData
import P.FaltingsHeightBounds.SemiabelianReduction.ProperGroupModelFibers
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GeometricallyConnected
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField Neron Arithmetic.AbelianHeights.Dual SmoothPlaces SpaceAnalyticAtCondition

theorem dimGrp : IntermediateFieldAlgebraicClosure_29 := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := haveIBaseChange K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.IsHomogeneousCoordsOf P x, θ, dim, hθ, fun F _ P => ⟨c.existsRelativeInequalityAt P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v hvImpl => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst hvImpl
    obtain ⟨Q, -, hQ⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem submoduleInProof_82 : SystemCharZeroCondition := fun K => ⟨⟨abelianVariety_5 K, NumberFieldAbelianVarietyCondition_11.neronEqZero, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨NumberFieldAbelianVarietyCondition_11.inlMemInr A B, fst _ _, snd _ _, NumberFieldAbelianVarietyCondition_11.dimIdentity_10 A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem toOverGrp : IntermediateFieldAlgebraicClosure_33 := fun _ A _ _ _ _ ⟨φ⟩ =>
  ExplicitAbelianVarieties.geometricallyConnected (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem dimEqIsNeron (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety K) (𝒩 : SmoothModel A (𝓞 K)), A.dim = g ∧ 𝒩.IsNeronInProof ∧ IsProper 𝒩.hom := by
  open ArithmeticAbelianHeightsCondition_70 in
  have hΔ : IsUnit weierstrassCurveProjective_2.Δ := by rw [oneIdentity_97]; exact isUnit_one
  open ArithmeticAbelianHeightsCondition_70 in
  obtain ⟨E, c, -, dim, hc, -⟩ := haveIBaseChange intermediateFieldAdjoin_16 weierstrassCurveProjective
  obtain ⟨M, j, smImpl, -, pb, -⟩ := arithmeticAbelianHeights_147 _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : AbelianVariety ArithmeticAbelianHeightsCondition_70.intermediateFieldAdjoin_16)
      (𝒩 : SmoothModel A (𝓞 ArithmeticAbelianHeightsCondition_70.intermediateFieldAdjoin_16)), A.dim = g ∧ StrictDerivationCondition 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, smoothModelAbelianVariety _ _, NumberFieldAbelianVarietyCondition_11.neronEqZero, categoryCompId, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.generic := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨NumberFieldAbelianVarietyCondition_11.inlMemInr A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (NumberFieldAbelianVarietyCondition_11.dimIdentity_10 _ _).trans (congrArg₂ (· + ·) d dim),
        h.inlMemInr (spaceInProof_11 (a := ArithmeticAbelianHeightsCondition_70.isIntegralOfPow) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.heightConjectureIffRoot_3 (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem posRed (law : AbelianVarietySmoothModelCondition) (red : IntermediateFieldAlgebraicClosure_20) : IntermediateFieldAlgebraicClosure := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := dimEqIsNeron g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end Arithmetic.AbelianHeights.Semiabelian
