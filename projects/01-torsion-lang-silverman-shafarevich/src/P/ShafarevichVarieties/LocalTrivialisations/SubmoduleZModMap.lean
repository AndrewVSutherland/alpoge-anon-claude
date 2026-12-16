import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.ProjectiveImmersions.FderivSelfOfNhds
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge

open hMap_20 in
theorem submoduleZModMap_2 : SubmoduleZModSourceData → IsOpenSourceCondition := by
  intro o n N k d a b J _ U G Z ε evalEqZero_3 pj s O Φ isOpenInProof_34 overSpec_2 hEvalIdentity_4 mv
  have fl := o.xNeZeroIsHomogeneousXNotMem
  have pt := o.injectiveNeSubmatrix
  have co := o.NumberFieldValuationCondition_3
  have polynomialMvPolynomial_3 := o.submoduleZMod_5
  have cl := o.hMap_16
  have hs := hEvalIdentity_4 overSpec_2
  have vr := polynomialMvPolynomial_3.2 n N k d a b J U G Z ε evalEqZero_3 pj
  have uniformPointsSucc := fun D c₀ c φ P (m : AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => existsMvPolynomialIdeal m t v hy ((vr t (hEvalIdentity_4 t.2) v).2 (c t) P _ (m.differentiableAtGtTop t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, Dt (G t) (elimGt d G t v) (ε t) (comapIffValuation ε Φ ⟨t, h⟩ v) c W p Y x → AbsoluteValueCastCondition μ' c W x) ∧
      ∀ μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (hEvalIdentity_4 h) v).1
      obtain ⟨μ', u, w⟩ := linearIndependentIdentity fl pt co (comapIffValuation ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t h
      obtain ⟨W, e, -⟩ := uniformPointsSucc D c₀ c φ P m ⟨t, h⟩ v _ subfieldInProof_10
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨isOpenInProof_34, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (hEvalIdentity_4 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.sourceInProof_4, m.differentiableAtGtTop, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => matrixInProof_140 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, subfieldInProof_10⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => continuousOnGtFderiv_2 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) matrixInProof_140 (fun _ _ _ => rfl) _ _
    · have := ((pj t (hEvalIdentity_4 t.2)).metric _ _ _ (m.differentiableAtGtTop t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [finiteDimensionalAdjoin, natAbsEqFactorial, evalIffAeval (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := uniformPointsSucc D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t t.2
    have q := m.eq t _ subfieldInProof_10
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.sourceInProof_4, m.differentiableAtGtTop t, q.2.2.1, q.2.1, ?_, (aevalEqEval m.isOpen subfieldInProof_10).mono fun y a => contDiffAtInProof_2 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties.Hodge
