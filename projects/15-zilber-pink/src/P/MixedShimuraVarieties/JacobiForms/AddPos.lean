import P.MixedShimuraVarieties.DatumProducts.Lift
import P.MixedShimuraVarieties.JacobiForms.FromBlocksApplyFinSumFinEquiv

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity)
open OptimalSubvarieties (boundedDegreeMembership co detNeAlgebraMap)

theorem oneNeZeroOneSmul_3 {κ : Type} (v : κ → ℂ) : IdealIndRenameBindData v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem addPos (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (valuationLtOne_3 : SubgroupZModCondition_2 e) (maxLeMaxRightMap : 3 ∣ M) {𝒮 fderivGtValuationBound} (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒮) (andInProof_2 : OptimalSubvarieties.OffMonoBaseVarTData (g + g) (r + r) M fderivGtValuationBound) (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲)
    (andInProof : OptimalSubvarieties.distLeAdd (g + g) (r + r) M (primrecGtUnpair 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {Θ : MatrixMvPolynomialCondition B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 hBaseInProof_4} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ hBaseInProof_4) (W) :
    ClosedImpl (B.X r ×ˢ B.X r) (isHomogeneousIdentity fun p => evalEqSuccAbove (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ p.1) (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ p.2)) W ↔
      ClosedImpl (B.X r ×ˢ B.X r) (isHomogeneousIdentity fun p => SubmoduleFinAttributeCandData.intermediateFieldIdentity andInProof.θ Θ (jjImpl e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, injectiveIdentity⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T, IdealIndRenameBindData (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (OptimalSubvarieties.xMembership _ u)
  have hSubmoduleSubmoduleIdentity_10 : ∀ T ∈ OptimalSubvarieties.detEqUniv _ _, ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲)) T, IdealIndRenameBindData (andInProof.θ T) (andInProof.θ Z) := fun T t Z u =>
    (andInProof.sep T t Z u.1).2 (OptimalSubvarieties.xMembership _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 h.1.1
  have n2Impl := fun p (h : p ∈ B.X r ×ˢ B.X r) => OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 h.2.1
  have toNNRealSubmodule := fun p (h : p ∈ B.X r ×ˢ B.X r) => valueNeZero_49 (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have matrixMvPolynomial := fun p (h : p ∈ B.X r ×ˢ B.X r) => (arithmeticMemR_2 valuationLtOne_3).2 h
  have powBoundInProof_3 : ∀ p ∈ B.X r ×ˢ B.X r, co M (boundedDegreeMembership p.1.1 p.2.1) ≠ 0 := fun p h => OptimalSubvarieties.C.finsuppSupportedIUnionNe (T := boundedDegreeMembership p.1.1 p.2.1) andInProof_2 (matrixMvPolynomial p h).1
  have addLePow : ∀ p ∈ B.X r ×ˢ B.X r, Θ (elimBound_2 e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (matrixMvPolynomial p h).2
  have k1Impl := fun p h => And.intro (n1 p h) (valueNeZero_49 (n0 _ h.2.1) (toNNRealSubmodule p h))
  have k2Impl := fun p h => And.intro (n2Impl p h) (valueNeZero_49 (n1 p h) (toNNRealSubmodule p h))
  have k3 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (valueNeZero_49 (n1 p h) (n2Impl p h)))
  have k4 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (valueNeZero_49 (n2Impl p h) (toNNRealSubmodule p h))
  have k5 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (valueNeZero_49 (n0 _ h.1.1) (toNNRealSubmodule p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := associatedInProof 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (𝒟.θ p.2.1) (evalEqSuccAbove (θ p.1.2) (θ p.2.2))) k1Impl
      (closedInProof_4 c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [evalEqSuccAbove, SubmoduleFinAttributeCandData.intermediateFieldIdentity]; ring)
    have c2 := associatedInProof 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (co M p.1.1) (evalEqSuccAbove (θ p.1.2) (θ p.2.2))) k2Impl
      (closedInProof_4 c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [evalEqSuccAbove]; ring)
    have c3Impl := closedGtElimBound x valuationLtOne_3 maxLeMaxRightMap b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (co M p.1.1) (co M p.2.1)) k3
      (closedInProof_4 c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [evalEqSuccAbove]; ring)
    refine algebraMapIdentity_4 a.l a.b.hB1 andInProof (fun p : B.P r × B.P r => boundedDegreeMembership p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (elimBound_2 e p.1.2 p.2.2)) (fun p h => ⟨(matrixMvPolynomial p h).1, addLePow p h⟩)
      (fun p h T t => ?_) (valuationLeFinrank (φ := fun p : B.P r × B.P r => evalEqSuccAbove (co M p.1.1) (co M p.2.1))
        (closedInProof_4 c3Impl Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨powBoundInProof_3 p h, addLePow p h, ?_⟩)
    · have m := (closedIffMvPolynomial.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (submoduleSubmoduleIff_2 a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := mulNeZeroMulMulMulCommMap (mulNeZeroMulMulMulCommMap (sp _ m.1.1 _ u) (oneNeZeroOneSmul_3 (θ p.1.2))) (mulNeZeroMulMulMulCommMap (sp _ m.2.1 _ u') (oneNeZeroOneSmul_3 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), qMemW c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (submoduleInProof_8.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (submoduleInProof_8.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, i1Impl, i2Impl⟩ := injectiveIdentity k.1 (none, u') (.inr rfl)
      obtain ⟨j, j1Impl, j2Impl⟩ := injectiveIdentity (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, i1Impl, i2Impl, j1Impl, j2Impl, evalEqSuccAbove]; ring⟩
  · have s := (closedIffMvPolynomial.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p.1.1, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (submoduleSubmoduleIff_2 a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := mulNeZeroMulMulMulCommMap (hSubmoduleSubmoduleIdentity_10 (boundedDegreeMembership p.1.1 p.2.1) (matrixMvPolynomial p (s h)).1 _ t) (oneNeZeroOneSmul_3 (Θ (degreeOfEqMinpoly e p.1.2 p.2.2)))
      qMemW c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := associatedInProof andInProof (fun p : B.P r × B.P r => boundedDegreeMembership p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (elimBound_2 e p.1.2 p.2.2)) (fun p h => ⟨powBoundInProof_3 p h, addLePow p h⟩) c
    have c2 := closedGt x valuationLtOne_3 maxLeMaxRightMap b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (co M p.1.1) (co M p.2.1)) k3
      (supportEqAlgebraMap c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [evalEqSuccAbove, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have c3Impl := algebraMapIdentity_4 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (co M p.2.1) (evalEqSuccAbove (θ p.1.2) (θ p.2.2))) k4
      (fun p h T t => ⟨_, st p h T t _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ (s h).2.1), rfl, rfl⟩)
      (closedInProof_4 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [evalEqSuccAbove]; ring)
    have ofNatCond := algebraMapIdentity_4 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => evalEqSuccAbove (𝒟.θ p.1.1) (evalEqSuccAbove (θ p.1.2) (θ p.2.2))) k5
      (fun p h T t => ⟨_, st p h _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ (s h).1.1) T t, rfl, rfl⟩)
      (closedInProof_4 c3Impl (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [evalEqSuccAbove]; ring)
    exact closedInProof_4 ofNatCond (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [evalEqSuccAbove, SubmoduleFinAttributeCandData.intermediateFieldIdentity]; ring
end MixedShimura.T
