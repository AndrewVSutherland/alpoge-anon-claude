import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactCoordinate

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace FunctorialResolution

section RangeAlgebraMapCondition_2

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def IsMaxContactHypersurface (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (orderAtLeastLocus A m) (U : Set ↥X) ∧ restrictIdeal H U = ⊤) ∨
      (∃ (n : ℕ) (c : EtaleChart p U n) (j : Fin n),
        restrictIdeal H U = c.coordIdeal {j} ∧ IsMaxContactCoord k p A m c j))

theorem isMaxContactHypersurface_iff (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    IsMaxContactHypersurface k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (orderAtLeastLocus A m) (U : Set ↥X) ∧ restrictIdeal H U = ⊤) ∨
          (∃ (n : ℕ) (c : EtaleChart p U n) (j : Fin n),
            restrictIdeal H U = c.coordIdeal {j} ∧ IsMaxContactCoord k p A m c j)) :=
  Iff.rfl

end RangeAlgebraMapCondition_2

section centerInProof

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem IsMaxContactHypersurface.orderAtLeastLocus_subset_support {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : IsMaxContactHypersurface k p A m H) (hm : 1 ≤ m) :
    orderAtLeastLocus A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, hcaseImpl⟩ := h x
  rcases hcaseImpl with ⟨hdisj, -⟩ | ⟨n, c, j, hH, hmcImpl⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.coordImpl j ∈ (maxContactIdeal k p A m).ideal ⟨U, hU⟩ :=
      (isMaxContactCoord_iff_coord_mem k p A m hU c j).mp hmcImpl
    have hHideal :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.coordImpl '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_span_coord hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (maxContactIdeal k p A m).ideal ⟨U, hU⟩ := by
      rw [hHideal, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : stalkIdeal H x ≤ stalkIdeal (maxContactIdeal k p A m) x := by
      rw [stalkIdeal_eq_map_germ H x ⟨U, hU⟩ hxU,
        stalkIdeal_eq_map_germ (maxContactIdeal k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (maxContactIdeal k p A m).support :=
      mem_support_maxContactIdeal_of_mem_orderAtLeastLocus k p A hm hx
    rw [mem_support_iff_stalkIdeal_le_maximalIdeal] at hx'
    have hfin : x ∈ H.support := by
      rw [mem_support_iff_stalkIdeal_le_maximalIdeal]
      exact hst.trans hx'
    exact hfin

end centerInProof

section Center

theorem hLeZ (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hZsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hZord : (Z.support : Set ↥P) ⊆ orderAtLeastLocus A μ)
    (hH : IsMaxContactHypersurface k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (hZord.trans (hH.orderAtLeastLocus_subset_support hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [schemeEqZ p Z hZsm] at h3

end Center

end FunctorialResolution
