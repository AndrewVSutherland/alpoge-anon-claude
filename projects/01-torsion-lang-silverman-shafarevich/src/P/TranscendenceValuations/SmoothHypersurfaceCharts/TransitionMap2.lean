import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.ResidueMaps.TransitionMap

set_option autoImplicit false
noncomputable section
open IntermediateField Set UniformBounds MvPolynomial
open DynamicalSetting (AlgebraicClosureCarrier)

namespace ProjectiveVarieties.K

theorem transitionMapInProof.transitionMapImpl {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : IntermediateFieldCharZeroCondition F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : IsTranscendenceBasisValuation k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), IsTranscendenceBasisValuation F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := isTranscendenceBasisElim hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem transitionMapInProof.trdegEqCardinal {F k : Type} [Field F] [Field k] [Algebra F k] (fg : IntermediateFieldCharZeroCondition F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem countInProof_12 : SmoothHypersurfacesProjectiveData → NumberFieldFinProdFinEquivCondition → MvPolynomialIsHomogeneousCondition_10 → MatrixUnivCondition_2 → ExpSymSubmoduleValuationSubringData → CountImpl → FlatIntermediateFieldCondition → SubringMatrixCondition_2 → IsAlgebraicAdjoinCondition_2 → NormedAddCommGroupInnerProduct →
    DerivationIntermediateFieldCondition_2 → AlgebraicClosureValuationSubring := by
  intro o evalIdentity_4 psImpl arrGt mulIdentity_28 co cs re bkImpl detMatrix addBound_2 k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ isHomogeneousIdentity rangeLeStar _ l m x π fg al hAlgebraMapNeZero_2 tm
  refine (evalIdentity_4 k E n q z D y μ isHomogeneousIdentity rangeLeStar l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, tendstoGtAtTop, finrankIdentity_2, natDegreeEqQ⟩ := arrGt k E n z D μ X isHomogeneousIdentity bu d0 (psImpl k E n z D μ X isHomogeneousIdentity bu l m x π hAlgebraMapNeZero_2 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, permInProof_13, ge, submoduleInProof_37⟩ := cs k E n r z D η isHomogeneousIdentity natDegreeEqQ.ind natDegreeEqQ.closed
    (co k E n r z D η isHomogeneousIdentity natDegreeEqQ.ind natDegreeEqQ.closed (mulIdentity_28 k E n z D μ X isHomogeneousIdentity bu r n η c ε z natDegreeEqQ))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π isHomogeneousIdentity submoduleInProof_37 hAlgebraMapNeZero_2 tm
  have := zeroLocusGt k Ω
  let _ : Algebra AlgebraicClosureCarrier E := ((algebraMap k E).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier k E := .of_algebraMap_eq' rfl
  let _ : Algebra AlgebraicClosureCarrier Ω := ((algebraMap k Ω).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower AlgebraicClosureCarrier Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have hTopUniqueIdentity : AdjoinRangeCondition_10 Ω y μ := ⟨top_unique fun a _ => le _ (rangeLeStar.1.ge trivial), rangeLeStar.2⟩
  have hIsAlgebraicIdentity : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have algebraMapIdentity_5 := IntermediateFieldCharZeroCondition.trans fg permInProof_13
  obtain ⟨s, t, hs⟩ := transitionMapInProof.trdegEqCardinal algebraMapIdentity_5
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := detMatrix Ω E _ r q _ w D' y μ algebraMapIdentity_5 hs submoduleInProof_37 ge hTopUniqueIdentity
    (bkImpl Ω E r q w D' y μ submoduleInProof_37 hTopUniqueIdentity l x hIsAlgebraicIdentity (ih r finrankIdentity_2 Ω q w D' y μ submoduleInProof_37 hTopUniqueIdentity l m' x π' algebraMapIdentity_5 hIsAlgebraicIdentity p0 tm'))
  refine addBound_2 k E n z D μ X isHomogeneousIdentity bu r η c ε Ω w D' tendstoGtAtTop natDegreeEqQ kl submoduleInProof_37 ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := transitionMapInProof.transitionMapImpl fg hd
  exact g.2.2 O n' u' i' h

end ProjectiveVarieties.K
