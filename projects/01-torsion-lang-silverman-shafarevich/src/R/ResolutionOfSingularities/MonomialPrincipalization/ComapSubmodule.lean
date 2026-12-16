import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialCenter

variable {X : Scheme.{u}}

private theorem foldr_mul_ofFn_eq_prod_2 {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem comapMemSubmonoid {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have honeImpl : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [honeImpl]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem image_comap_eq_range_get (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, hEi⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [hEi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem isMonomialNear_iff_exists_pow_prod (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsMonomialNear E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem isMonomialNear_iff_mem_closure (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsMonomialNear E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [isMonomialNear_iff_exists_pow_prod]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [image_comap_eq_range_get, ha, foldr_mul_ofFn_eq_prod_2, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [image_comap_eq_range_get, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [foldr_mul_ofFn_eq_prod_2, ha]

theorem IsMonomialNear.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (isMonomialNear_iff_mem_closure E M x).mp hM
  refine (isMonomialNear_iff_mem_closure E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, hDw⟩ := hw
  have hDw' : D.comap U.ι = w := hDw
  subst hDw'
  by_cases hDtop : D = ⊤
  · have honeImpl : D.comap U.ι = 1 := by
      simp [hDtop, Scheme.IdealSheafData.one_eq_top]
    rw [honeImpl]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD hDtop, rfl⟩

theorem IsMonomialNear.congr_setOf {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x :=
  hM.mono fun D hD hNeInProof => (((Set.ext_iff.mp h) D).mp ⟨hD, hNeInProof⟩).1

theorem IsMonomialNear.congr_sameNontrivialBoundary {E E' : List X.IdealSheafData}
    (h : MarkedIdealWithBoundary.SameNontrivialBoundary E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x :=
  hM.congr_setOf h.setOf_mem_ne_top_eq

theorem isMonomialNearIff {E E' : List X.IdealSheafData}
    (h : MarkedIdealWithBoundary.SameNontrivialBoundary E E') (M : X.IdealSheafData) (x : ↥X) :
    IsMonomialNear E M x ↔ IsMonomialNear E' M x :=
  ⟨fun hM => hM.congr_sameNontrivialBoundary h, fun hM => hM.congr_sameNontrivialBoundary h.symm⟩

theorem isLocallyMonomialTriple_withBoundary (hG : MonomialGeometryHypotheses.{u})
    (T : MarkedIdealWithBoundary.{u}) (hT : IsLocallyMonomialTriple T)
    (E' : List T.scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary T.boundary E') :
    IsLocallyMonomialTriple (T.withBoundary E') :=
  { valid := hG.withBoundary_valid T hT.valid E' hE
    monomialNear := fun x hx => (hT.monomialNear x hx).congr_sameNontrivialBoundary hE }

theorem IsMonomialNear.comapSubmodule {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : IsMonomialNear E I (g y)) :
    IsMonomialNear (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (isMonomialNear_iff_mem_closure E I (g y)).mp h
  refine (isMonomialNear_iff_mem_closure (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine comapMemSubmonoid (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end MonomialCenter

end FunctorialResolution

end
