import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MarkedSequenceOfBlowups

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem projectionToBase_zero (s : MarkedSequenceOfBlowups p I m E) :
    s.toSequenceOfBlowups.objSpec 0 = s.toSequenceOfBlowups.isoZero.hom := by
  have h0 : s.toSequenceOfBlowups.transitionMapImpl (le_refl 0) = 𝟙 (s.toSequenceOfBlowups.schemeAt 0) := by
    rw [SequenceOfBlowups.transitionMap_def]
    have hidImpl : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [hidImpl, CategoryTheory.Functor.map_id]
  rw [SequenceOfBlowups.projectionToBase_def, h0, Category.id_comp]

theorem projectionToBase_succ_apply (s : MarkedSequenceOfBlowups p I m E) (i : ℕ)
    (x : ↥(s.toSequenceOfBlowups.schemeAt (i + 1))) :
    (s.toSequenceOfBlowups.objSpec (i + 1)).base x =
      (s.toSequenceOfBlowups.objSpec i).base ((s.toSequenceOfBlowups.transitionMapSucc i).base x) := by
  have h : s.toSequenceOfBlowups.transitionMapSucc i ≫ s.toSequenceOfBlowups.objSpec i =
      s.toSequenceOfBlowups.objSpec (i + 1) := by
    rw [s.toSequenceOfBlowups.blowupMorphism_eq_transitionMap i]
    exact s.toSequenceOfBlowups.transitionMap_comp_projectionToBase (Nat.le_succ i)
  rw [← h]
  rfl

theorem transitionMapIdentity_7 (s : MarkedSequenceOfBlowups p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toSequenceOfBlowups.schemeAt (i + 1))) :
    (s.toSequenceOfBlowups.transitionMapImpl (hj.trans (Nat.le_succ i))).base x =
      (s.toSequenceOfBlowups.transitionMapImpl hj).base ((s.toSequenceOfBlowups.transitionMapSucc i).base x) := by
  have h : s.toSequenceOfBlowups.transitionMapSucc i ≫ s.toSequenceOfBlowups.transitionMapImpl hj =
      s.toSequenceOfBlowups.transitionMapImpl (hj.trans (Nat.le_succ i)) := by
    rw [s.toSequenceOfBlowups.blowupMorphism_eq_transitionMap i]
    exact s.toSequenceOfBlowups.transitionMap_trans hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem boundary_lengthImpl (s : MarkedSequenceOfBlowups p I m E) (i : ℕ) (hi : i ≤ s.toSequenceOfBlowups.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toSequenceOfBlowups.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.boundary_succ n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem idealBound_34 (s : MarkedSequenceOfBlowups p I m E) (i : ℕ)
    (hi : i < s.toSequenceOfBlowups.length) :
    (s.ideal i).comap (s.toSequenceOfBlowups.transitionMapSucc i) ≤ s.ideal (i + 1) := by
  rw [← s.ideal_succ i hi]
  exact fun U => Ideal.mul_le_right

theorem support_ideal_succ_subset_preimage (s : MarkedSequenceOfBlowups p I m E) (i : ℕ)
    (hi : i < s.toSequenceOfBlowups.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toSequenceOfBlowups.schemeAt (i + 1)))) ⊆
      ⇑(s.toSequenceOfBlowups.transitionMapSucc i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toSequenceOfBlowups.schemeAt i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.idealBound_34 i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem idealSubsetObjSpec (s : MarkedSequenceOfBlowups p I m E) (i : ℕ)
    (hi : i ≤ s.toSequenceOfBlowups.length) :
    (((s.ideal i).support : Set ↥(s.toSequenceOfBlowups.schemeAt i))) ⊆
      ⇑(s.toSequenceOfBlowups.objSpec i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.ideal_zero, s.projectionToBase_zero]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toSequenceOfBlowups.length := Nat.lt_of_succ_le hi
    have h1 : (s.toSequenceOfBlowups.transitionMapSucc n).base x ∈
        ((s.ideal n).support : Set ↥(s.toSequenceOfBlowups.schemeAt n)) :=
      s.support_ideal_succ_subset_preimage n hn hx
    have h2 : (s.toSequenceOfBlowups.objSpec n).base ((s.toSequenceOfBlowups.transitionMapSucc n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toSequenceOfBlowups.objSpec (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.projectionToBase_succ_apply n x]
    exact h2

theorem centerSubsetObjSpec (s : MarkedSequenceOfBlowups p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toSequenceOfBlowups.length) :
    (((s.toSequenceOfBlowups.center i).support : Set ↥(s.toSequenceOfBlowups.schemeAt i))) ⊆
      ⇑(s.toSequenceOfBlowups.objSpec i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ orderAtLeastLocus (s.ideal i) m := s.center_order i hi hx
  have h2 : x ∈ orderAtLeastLocus (s.ideal i) 1 :=
    orderAtLeastLocus_subset_of_le (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toSequenceOfBlowups.schemeAt i)) :=
    (mem_orderAtLeastLocus_one_iff (s.ideal i) x).mp h2
  exact s.idealSubsetObjSpec i (le_of_lt hi) h3

theorem centersLieOverSupport (s : MarkedSequenceOfBlowups p I m E) (hm : 1 ≤ m) :
    s.toSequenceOfBlowups.CentersLieOver ((I.support : Set ↥X)) := by
  intro i hi
  exact s.centerSubsetObjSpec hm i hi

end MarkedSequenceOfBlowups

theorem MarkedIdealWithBoundary.IsAdmissibleImpl.isNoetherianImpl {T : MarkedIdealWithBoundary.{u}} (hV : T.IsAdmissibleImpl) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.objSpec := hV.quasiCompactImpl
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact isNoetherian_of_locallyOfFiniteType T.objSpec

end FunctorialResolution
