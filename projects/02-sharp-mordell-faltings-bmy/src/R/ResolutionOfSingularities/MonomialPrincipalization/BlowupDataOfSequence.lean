import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedPullbackSquare
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAlongBlowupSequence
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionResolution
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.CompanionIdealReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.DisjointCentersPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.MapToEarlierScheme
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem toMarkedSequence_projectionToBase_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    s.toMarkedSequenceOfBlowups.toSequenceOfBlowups.objSpec i = s.proj i :=
  (s.projectionToBase_eq_toSequenceOfBlowups i).symm

theorem isPullbackBlowupSequence_congr (F : PrincipalizationAssignment.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (IBImpl : B.IdealSheafData) (mBImpl : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (specCommRingCat_12 specCommRingCat_14 : Q ⟶ Spec (CommRingCat.of k₂)) (specCommRingCat_13 specCommRingCat_15 : Q.IdealSheafData) (monotoneInProof_26 specCommRingCat_11 : ℕ)
    (idealSheafData_13 idealSheafData_14 : List Q.IdealSheafData)
    (hp : specCommRingCat_12 = specCommRingCat_14) (hI : specCommRingCat_13 = specCommRingCat_15) (hm : monotoneInProof_26 = specCommRingCat_11) (hE : idealSheafData_13 = idealSheafData_14)
    (h : IsPullbackBlowupSequence q (F (MarkedIdealWithBoundary.mk k₂ Q specCommRingCat_12 specCommRingCat_13 monotoneInProof_26 idealSheafData_13)).toSequenceOfBlowups
        (F (MarkedIdealWithBoundary.mk k₁ B pB IBImpl mBImpl EB)).toSequenceOfBlowups) :
    IsPullbackBlowupSequence q (F (MarkedIdealWithBoundary.mk k₂ Q specCommRingCat_14 specCommRingCat_15 specCommRingCat_11 idealSheafData_14)).toSequenceOfBlowups
      (F (MarkedIdealWithBoundary.mk k₁ B pB IBImpl mBImpl EB)).toSequenceOfBlowups := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem monomialCenterIsLocallyMonomial {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : MonomialCenter.IsLocallyMonomialTriple (MarkedIdealWithBoundary.mk k X p₁ I₁ m₁ E₁)) :
    MonomialCenter.IsLocallyMonomialTriple (MarkedIdealWithBoundary.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length {X : Scheme.{u}} (s : SequenceOfBlowups X) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length = s.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_length]
  rfl

private theorem ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt {X : Scheme.{u}} (s : SequenceOfBlowups X) (j : ℕ) :
    (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.schemeAt j = s.schemeAt j :=
  (BlowupSequenceData.toSequenceOfBlowups_schemeAt _ j).trans (BlowupSequenceData.ofSequenceOfBlowups_schemeAt s j)

private theorem le_length_of_le_ofSequenceOfBlowups_length {X : Scheme.{u}} (s : SequenceOfBlowups X) {j : ℕ}
    (hj : j ≤ (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length) : j ≤ s.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at hj
  exact hj

private theorem le_ofSequenceOfBlowups_length_of_le_length {X : Scheme.{u}} (s : SequenceOfBlowups X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
  exact hj

theorem BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups {X : Scheme.{u}} (t : SequenceOfBlowups X) (j : ℕ) :
    (BlowupSequenceData.ofSequenceOfBlowups t).toSequenceOfBlowupsAux.objSpec j = t.objSpec j :=
  (BlowupSequenceData.toSequenceOfBlowups_projectionToBase (BlowupSequenceData.ofSequenceOfBlowups t) j).trans (BlowupSequenceData.ofSequenceOfBlowups_projectionToBase t j)

namespace SequenceOfBlowupsPullback

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X}

private def ofSequenceOfBlowupsMap (c : SequenceOfBlowupsPullback φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length) :
    (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.schemeAt j ⟶ (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.schemeAt (c.idx j) :=
  eqToHom (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s' j) ≫ c.map j (le_length_of_le_ofSequenceOfBlowups_length s' hj) ≫
    eqToHom (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s (c.idx j)).symm

private theorem index_ofSequenceOfBlowups_length (c : SequenceOfBlowupsPullback φ s' s) :
    c.idx (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length = (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s', BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s]
  exact c.idx_length

private theorem index_lt_ofSequenceOfBlowups_length (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length →
      c.idx j < (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at hj
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
  exact c.idx_lt j hj

private theorem index_lt_index_succ_of_lt_length_ofSequenceOfBlowups (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at hj
  exact c.idx_strictMono j hj

private theorem ofSequenceOfBlowups_map_eq (c : SequenceOfBlowupsPullback φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length) :
    ofSequenceOfBlowupsMap c j hj = c.map j (le_length_of_le_ofSequenceOfBlowups_length s' hj) := by
  show 𝟙 (s'.schemeAt j) ≫ c.map j (le_length_of_le_ofSequenceOfBlowups_length s' hj) ≫ 𝟙 (s.schemeAt (c.idx j))
      = c.map j (le_length_of_le_ofSequenceOfBlowups_length s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem isPullback_congr {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem isPullback_projectionToBase_ofSequenceOfBlowups (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length),
      IsPullback (ofSequenceOfBlowupsMap c j hj) ((BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.objSpec j)
        ((BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.objSpec (c.idx j)) φ := by
  intro j hj
  exact isPullback_congr (ofSequenceOfBlowups_map_eq c j hj).symm
    (BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s' j).symm
    (BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s (c.idx j)).symm rfl
    (c.isPullback j (le_length_of_le_ofSequenceOfBlowups_length s' hj))

private theorem ofSequenceOfBlowups_transitionMap_2 {W : Scheme.{u}} (t : SequenceOfBlowups W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl h = t.transitionMapImpl h := by
  induction h with
  | refl =>
      have e1 : (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl (le_refl i) = 𝟙 ((BlowupSequenceData.ofSequenceOfBlowups t).obj i) := by
        rw [BlowupSequenceData.transitionMap_refl]
      have e2 : t.transitionMapImpl (le_refl i) = 𝟙 (t.schemeAt i) := by
        rw [SequenceOfBlowups.transitionMap_self_eq_id]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have hmapImpl : (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl (Nat.le_succ m) = t.transitionMapSucc m :=
        (BlowupSequenceData.transitionMap_succ (BlowupSequenceData.ofSequenceOfBlowups t) m).trans (BlowupSequenceData.ofSequenceOfBlowups_blowupMorphism t m)
      have h1 : (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl (Nat.le_trans hm (Nat.le_succ m))
          = (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl (Nat.le_succ m) ≫ (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl hm :=
        (BlowupSequenceData.transitionMap_comp_transitionMap (BlowupSequenceData.ofSequenceOfBlowups t) hm (Nat.le_succ m)).symm
      have h2aImpl : (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl (Nat.le_succ m) ≫ (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl hm
          = t.transitionMapSucc m ≫ (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl hm :=
        congrArg (fun f : t.schemeAt (m + 1) ⟶ t.schemeAt m => f ≫ (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl hm) hmapImpl
      have h2b : t.transitionMapSucc m ≫ (BlowupSequenceData.ofSequenceOfBlowups t).transitionMapImpl hm
          = t.transitionMapSucc m ≫ t.transitionMapImpl hm :=
        congrArg (fun g : t.schemeAt m ⟶ t.schemeAt i => t.transitionMapSucc m ≫ g) ih
      have h3 : t.transitionMapSucc m ≫ t.transitionMapImpl hm = t.transitionMapImpl (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap]
        exact SequenceOfBlowups.transitionMap_trans t hm (Nat.le_succ m)
      exact h1.trans (h2aImpl.trans (h2b.trans h3))

private theorem ofSequenceOfBlowups_toSequenceOfBlowups_transitionMap {W : Scheme.{u}} (t : SequenceOfBlowups W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupSequenceData.ofSequenceOfBlowups t).toSequenceOfBlowupsAux.transitionMapImpl h = t.transitionMapImpl h :=
  (BlowupSequenceData.toSequenceOfBlowups_transitionMap (BlowupSequenceData.ofSequenceOfBlowups t) h).trans (ofSequenceOfBlowups_transitionMap_2 t h)

private theorem ofSequenceOfBlowups_toSequenceOfBlowups_blowupMorphism {W : Scheme.{u}} (t : SequenceOfBlowups W) (i : ℕ) :
    (BlowupSequenceData.ofSequenceOfBlowups t).toSequenceOfBlowupsAux.transitionMapSucc i = t.transitionMapSucc i :=
  (SequenceOfBlowups.blowupMorphism_eq_transitionMap ((BlowupSequenceData.ofSequenceOfBlowups t).toSequenceOfBlowupsAux) i).trans
    ((ofSequenceOfBlowups_toSequenceOfBlowups_transitionMap t (Nat.le_succ i)).trans
      (SequenceOfBlowups.blowupMorphism_eq_transitionMap t i).symm)

private theorem ofSequenceOfBlowups_blowupMorphism_comp_map (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length),
      (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.transitionMapSucc j ≫ ofSequenceOfBlowupsMap c j (le_of_lt hj) =
        ofSequenceOfBlowupsMap c (j + 1) hj ≫
          (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (index_lt_index_succ_of_lt_length_ofSequenceOfBlowups c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at h
    exact h
  rw [ofSequenceOfBlowups_map_eq c j (le_of_lt hj), ofSequenceOfBlowups_map_eq c (j + 1) hj,
    ofSequenceOfBlowups_toSequenceOfBlowups_blowupMorphism, ofSequenceOfBlowups_toSequenceOfBlowups_transitionMap]
  exact c.step j hlt

private theorem eqToHomIdentity {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem center_ofSequenceOfBlowups_eq_comap (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length),
      (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.center j =
        ((BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.center (c.idx j)).comap (ofSequenceOfBlowupsMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s'))
  have hmapImpl : ofSequenceOfBlowupsMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eqToHomIdentity (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s' j) (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s (c.idx j)).symm
      (c.map j (le_length_of_le_ofSequenceOfBlowups_length s' (le_of_lt hj)))
  rw [hmapImpl]
  exact c.center_comap j hj'

private theorem center_ofSequenceOfBlowups_ne_top (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length →
      (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s'))
  exact c.center_ne_top j hj'

private theorem ofSequenceOfBlowups_ne_of_mem_unmatched_center (c : SequenceOfBlowupsPullback φ s' s) :
    ∀ i : ℕ, i < (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length →
      (∀ j : ℕ, j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length → c.idx j ≠ i) →
      ∀ z : ↥((BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.schemeAt i),
        z ∈ ((BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.objSpec i).base z := by
  intro i hi hmiss z hz x'
  have hi' : i < s.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at hi
    exact hi
  have hmiss' : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine hmiss j ?_
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hj
  have h := c.omitted i hi' hmiss' z hz x'
  rw [BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s i]
  exact h

def toDataImpl (c : SequenceOfBlowupsPullback φ s' s) :
    SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux where
  idx := c.idx
  map := ofSequenceOfBlowupsMap c
  idx_length := index_ofSequenceOfBlowups_length c
  idx_lt := index_lt_ofSequenceOfBlowups_length c
  idx_strictMono := index_lt_index_succ_of_lt_length_ofSequenceOfBlowups c
  isPullback := isPullback_projectionToBase_ofSequenceOfBlowups c
  step := ofSequenceOfBlowups_blowupMorphism_comp_map c
  center_comap := center_ofSequenceOfBlowups_eq_comap c
  center_ne_top := center_ofSequenceOfBlowups_ne_top c
  omitted := ofSequenceOfBlowups_ne_of_mem_unmatched_center c

private def transportedMap
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux)
    (j : ℕ) (hj : j ≤ s'.length) : s'.schemeAt j ⟶ s.schemeAt (c.idx j) :=
  eqToHom (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s' j).symm ≫ c.map j (le_ofSequenceOfBlowups_length_of_le_length s' hj) ≫
    eqToHom (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s (c.idx j))

private theorem ofSequenceOfBlowups_index_length
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    c.idx s'.length = s.length := by
  have h := c.idx_length
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s', BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length s] at h
  exact h

private theorem ofSequenceOfBlowups_index_lt_length
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hj
  have h := c.idx_lt j hj'
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at h
  exact h

private theorem index_lt_index_succ_of_lt_length
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.idx_strictMono j ?_
  rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
  exact hj

private theorem transportedMap_eq_map
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux)
    (j : ℕ) (hj : j ≤ s'.length) :
    transportedMap c j hj = c.map j (le_ofSequenceOfBlowups_length_of_le_length s' hj) :=
  eqToHomIdentity (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s' j).symm (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s (c.idx j))
    (c.map j (le_ofSequenceOfBlowups_length_of_le_length s' hj))

private theorem isPullback_transportedMap
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (transportedMap c j hj) (s'.objSpec j) (s.objSpec (c.idx j)) φ := by
  intro j hj
  exact isPullback_congr (transportedMap_eq_map c j hj).symm (BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s' j)
    (BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s (c.idx j)) rfl
    (c.isPullback j (le_ofSequenceOfBlowups_length_of_le_length s' hj))

private theorem blowupMorphism_comp_map_of_ofSequenceOfBlowups
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.transitionMapSucc j ≫ transportedMap c j (le_of_lt hj) =
        transportedMap c (j + 1) hj ≫ s.transitionMapImpl (le_of_lt (index_lt_index_succ_of_lt_length c j hj)) := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hj
  have key := c.step j hj'
  rw [ofSequenceOfBlowups_toSequenceOfBlowups_blowupMorphism, ofSequenceOfBlowups_toSequenceOfBlowups_transitionMap] at key
  rw [transportedMap_eq_map c j (le_of_lt hj), transportedMap_eq_map c (j + 1) hj]
  exact key

private theorem center_eq_comap_transportedMap
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (transportedMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hj
  have hmapImpl : transportedMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eqToHomIdentity (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s' j).symm (ofSequenceOfBlowups_toSequenceOfBlowups_schemeAt s (c.idx j))
      (c.map j (le_ofSequenceOfBlowups_length_of_le_length s' (le_of_lt hj)))
  rw [hmapImpl]
  exact c.center_comap j hj'

private theorem center_ne_top_of_pullback_ofSequenceOfBlowups
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hj
  exact c.center_ne_top j hj'

private theorem ofSequenceOfBlowups_projectionToBase_ne
    (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.schemeAt i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.objSpec i).base z := by
  intro i hi hmiss z hz x'
  have hi' : i < (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length]
    exact hi
  have hmiss' : ∀ j : ℕ, j < (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux.length → c.idx j ≠ i := by
    intro j hj
    refine hmiss j ?_
    rw [BlowupSequenceData.toSequenceOfBlowups_ofSequenceOfBlowups_length] at hj
    exact hj
  have h := c.omitted i hi' hmiss' z hz x'
  rw [BlowupSequenceData.projectionToBase_toSequenceOfBlowups_ofSequenceOfBlowups s i] at h
  exact h

def ofBlowupDataOfSeq (c : SequenceOfBlowupsPullback φ (BlowupSequenceData.ofSequenceOfBlowups s').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups s).toSequenceOfBlowupsAux) :
    SequenceOfBlowupsPullback φ s' s where
  idx := c.idx
  map := transportedMap c
  idx_length := ofSequenceOfBlowups_index_length c
  idx_lt := ofSequenceOfBlowups_index_lt_length c
  idx_strictMono := index_lt_index_succ_of_lt_length c
  isPullback := isPullback_transportedMap c
  step := blowupMorphism_comp_map_of_ofSequenceOfBlowups c
  center_comap := center_eq_comap_transportedMap c
  center_ne_top := center_ne_top_of_pullback_ofSequenceOfBlowups c
  omitted := ofSequenceOfBlowups_projectionToBase_ne c

end SequenceOfBlowupsPullback

end FunctorialResolution

end
