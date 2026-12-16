import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.ProjectiveImmersions.Isomorphic
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge

open IsCompactRangeMemNhdsProdIffTheory in
theorem keyIsOpenMap : SubmoduleZModSourceData → IsOpenHomeomorphCondition := by
  intro o n N k d a b J _ U G Z ε evalEqZero_3 pj s hs
  have fl := o.xNeZeroIsHomogeneousXNotMem
  have ge := o.logLeSubmodule
  have gc := o.finitePlaceLeHeight
  have logLeNatAbs := o.sourceInProof_5
  have nb := o.sourceInProof
  classical
  have key := existsMvPolynomialIdeal fl ge gc logLeNatAbs evalEqZero_3 pj hs
  have instIsUltrametricDistMatrix := evalEqZero_3.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (ValuationSubmonoidCondition (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A smulVecMul h => by
      filter_upwards [instIsUltrametricDistMatrix, existsIdealWellFoundedGt evalEqZero_3 hs A smulVecMul fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t nInProof_4 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t nInProof_4).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 h6Impl h7 using fun x => (key x).2 δ δ0
  have finrankEqProd : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, hMulEqMono_2, toSubringMembership⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (finrankEqProd x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and instIsUltrametricDistMatrix))
  choose e he using fun t : W => IsCompactRangeMemNhdsProdIffTheory.isomorphicImpl_2 _ (IsCompactRangeMemNhdsProdIffTheory.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (IsCompactRangeMemNhdsProdIffTheory.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ ValuationSubmonoidCondition (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have addBound_2 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((h6Impl x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (finrankEqProd x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have ratFuncEqTop : (addBound_2 ⟨s, toSubringMembership⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, toSubringMembership⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show ValuationSubmonoidCondition (G s) (ε s x) (ε s x)
    rw [← r]
    refine (aevalIffArithmeticAction (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := matrixNeInl m.1
    rw [matrixInProof_140]
    field_simp
    ring
  refine ⟨W, toSubringMembership, hMulEqMono_2, fun t m => (hW m).2.2, fun t => (addBound_2 t).homeoOfEquivCompactToT2, ratFuncEqTop, fun x t rangeIdentity_4 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW rangeIdentity_4).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod hMulEqMono_2), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (h6Impl x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, rangeIdentity_4⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).differentiableAtGtTop _]
  · obtain ⟨ht, q1Impl, q2Impl, q3Impl⟩ := h7 x₀ _ _ r.1
    have q : (addBound_2 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ q2Impl
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv q1Impl.2.1, q3Impl⟩

end ProjectiveVarieties.Hodge
