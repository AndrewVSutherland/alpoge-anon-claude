import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.SinCos
import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.SiegelModularVarieties.UniformizingMaps.Chart
import P.PureShimuraVarieties.LieLattices.CenterInvariant
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix Complex Filter Topology PureShimura.L
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ}

theorem ofRealIdentity_9 (h : MvPolynomialIsHomogeneousCondition D.L g) (y : MatrixMvPolynomialCondition D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_9 ?_
  rw [N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem ofRealIdentity_19 (ch : N.EqvSymCondition) (h : AutomorphicForms.StarCastGtCondition D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := ofRealIdentity_9 h.1.2 x
  have b := ofRealIdentity_9 h.1.2 y
  have c := comapIdentityEqOfReal g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [Dt.co, Dt.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem idealMembership_2 {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := OptimalSubvarieties.UniformizingMaps.zEqZero (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem valuationEqMinpoly (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (addBound_3 : F.LieSubmoduleCondition) (c2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) : CoprimeSubalgebraConditionCondition := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have aevalMemSubmodule := GaloisActionOnPoints.CosAddSinAddTheory.subsemiringDepIffMvPolynomial.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (AutomorphicForms.P.normLeC hx)
  obtain ⟨-, -, -, -, -, w1Impl, w2Impl, -⟩ := addBound_3 D V x o
  have j1Impl : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨AutomorphicForms.P.connectedComponentInEqCastGtEq hx ▸ (J.bij.1 v m).1, J.toMatrixIsOpenConvexIsConnectedData.co m⟩
  have j2Impl : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((AutomorphicForms.P.connectedComponentInEqCastGtEq hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.differentiableOnIdentity.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨z1Impl, z2Impl⟩ := j2Impl x hx
  rw [show D.co x x = 0 by rw [Dt.co, show D.pm x *ᵥ comapIdentity x = 0 from N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero (valueEqZero_5 _), mulVec_zero, smul_zero],
    mulVec_zero] at z1Impl z2Impl
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, mulIdentity_150 (yMemPts hx)]
  have primrecGtUnpair_2 : ∀ (α : FlipCondition D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((matrixInProof_4 α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [matrixInProof_4, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((matrixInProof_4 δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨toCMemIntegralBound.2 fun φ => (primrecGtUnpair_2 δ φ ξ).symm ▸ mp.le ⟨_, toCMemIntegralBound.1 m.1 φ, rfl⟩, ((matrixInProof_4 δ).map ofReal).mulVecLin ξ, by
      have := ofRealIdentity_9 aevalMemSubmodule.1.2 x
      rw [show matrixInProof_4 δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ w2Impl).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.minpolyIdentity V x) → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.minpolyIdentity V x) → ℂ) →L[ℂ] Fin (D.minpolyIdentity V x) → ℂ, ∀ w, T (L w) = (matrixInProof_4 δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ z1Impl))).mono fun w m => (j1Impl _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.differentiableOnIdentity.2).trans (sl _ (t1 w))))
  obtain ⟨k1Impl, k2Impl, k3⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.minpolyIdentity V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.differentiableOnIdentity.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((naturalInProof_48.analyticAtGtMatrix ch auImpl rangeLeStar J.toMatrixIsOpenConvexIsConnectedData ((AutomorphicForms.P.connectedComponentInEqCastGtEq hx).symm ▸ AutomorphicForms.P.mvPolynomialEqSum) z1Impl).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, z2Impl, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have i1Impl : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (naturalInProof_48.analyticAtGtMatrix ch auImpl rangeLeStar K.toMatrixIsOpenConvexIsConnectedData hx k1Impl)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D K.toMatrixIsOpenConvexIsConnectedData
  have analyticAtGtPolynomial := fun k => (differentiableAtGtTop _).1 (B.differentiableAtGtTop k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (analyticAtGtPolynomial k _ k1Impl).div (analyticAtGtPolynomial i₀ _ k1Impl) (k2Impl.symm ▸ n)
  obtain ⟨f, i2Impl⟩ := MonodromyFramework.chartImpl B analyticAtGtPolynomial k1Impl (k2Impl.symm ▸ n)
  have hAnalyticAtPiIffIdentity := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := idealMembership_2 (hAnalyticAtPiIffIdentity.comp_of_eq a1 a2) (by rw [cp _ hAnalyticAtPiIffIdentity]; exact i2Impl.comp i1Impl) L fun w e => t2 (by
    have s : T w ∈ integralBound (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := toCMemIntegralBound.2 fun φ => ⟨toCMemIntegralBound.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← primrecGtUnpair_2, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero ((Submodule.span_le (p := LinearMap.ker (D.ofRealIdentity_2 x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (comapIdentityIdentity_4 x _).trans ((congrArg comapIdentity (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have mapDomainEqDegree : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.submoduleSubmodule V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, z2Impl, Function.comp_def] using (((J.analyticAtGtPolynomial.1 _ z1Impl).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (w1Impl _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono mapDomainEqDegree))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (j2Impl _ (aevalMemSubmodule.2 _ m.1)).2
  rw [ofRealIdentity_19 ch aevalMemSubmodule hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
