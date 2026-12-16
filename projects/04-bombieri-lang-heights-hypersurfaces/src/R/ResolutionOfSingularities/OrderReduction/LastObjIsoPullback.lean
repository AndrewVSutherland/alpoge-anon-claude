import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.AppendIsomorphism
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.StrictPullbackBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem strictTransformEqTop {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    strictTransform f Z ⊤ = ⊤ := by
  have h := comap_le_strictTransform f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ strictTransform f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem BlowupSequenceData.iteratedStrictTransform_top {X : Scheme.{u}} (d : BlowupSequenceData X) (i : ℕ) :
    d.injectiveIdentity_2 i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [BlowupSequenceData.iteratedStrictTransform_zero]
      simp
  | succ i ih =>
      rw [BlowupSequenceData.iteratedStrictTransform_succ_2, ih, strictTransformEqTop]

structure BlowupSequenceData.SchemeBlowupSequenceDataIsoTakeData_2 {X : Scheme.{u}} (s₁ s₂ : BlowupSequenceData X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  hIsoEqIsoZero : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  naturalInProof_31 : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  naturalInProof_29 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def BlowupSequenceData.SchemeBlowupSequenceDataIsoTakeData_2.lastObjIsoPullback {X : Scheme.{u}} {s₁ s₂ : BlowupSequenceData X} (e : s₁.SchemeBlowupSequenceDataIsoTakeData_2 s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem centerIdentity_3 {X : Scheme.{u}} (s : BlowupSequenceData X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def BlowupSequenceData.isoIso {X : Scheme.{u}} (s : BlowupSequenceData X) : s.SchemeBlowupSequenceDataIsoTakeData_2 s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  hIsoEqIsoZero := by rw [Iso.refl_hom, Category.id_comp]
  naturalInProof_31 := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  naturalInProof_29 := fun i _ => centerIdentity_3 s i

structure BlowupSequenceData.SchemeBlowupSequenceDataIsoTakeData {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : BlowupSequenceData Y₁) (t₂ : BlowupSequenceData Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  hIsoEqIsoZero : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  naturalInProof_31 : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  naturalInProof_29 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def BlowupSequenceData.SchemeBlowupSequenceDataIsoTakeData_2.blowupSequenceDataIso {X : Scheme.{u}} {s₁ s₂ : BlowupSequenceData X}
    (e : s₁.SchemeBlowupSequenceDataIsoTakeData_2 s₂) : BlowupSequenceData.SchemeBlowupSequenceDataIsoTakeData (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  hIsoEqIsoZero := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.hIsoEqIsoZero
  naturalInProof_31 := e.naturalInProof_31
  naturalInProof_29 := e.naturalInProof_29

private theorem markedIdealWithBoundaryIdentity_5 {X : Scheme.{u}} :
    MarkedIdealWithBoundary.nontrivialPart ([] : List X.IdealSheafData) = [] := rfl

private theorem markedIdealWithBoundaryIdentity_2 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    MarkedIdealWithBoundary.nontrivialPart ((⊤ : X.IdealSheafData) :: L)
      = MarkedIdealWithBoundary.nontrivialPart L := by
  simp [MarkedIdealWithBoundary.nontrivialPart]

private theorem markedIdealWithBoundaryIdentity {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    MarkedIdealWithBoundary.nontrivialPart (D :: L) = D :: MarkedIdealWithBoundary.nontrivialPart L := by
  simp [MarkedIdealWithBoundary.nontrivialPart, h]

private theorem markedIdealWithBoundaryIdentity_4 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    MarkedIdealWithBoundary.nontrivialPart [D] = [D] := by
  rw [markedIdealWithBoundaryIdentity h, markedIdealWithBoundaryIdentity_5]

theorem MarkedIdealWithBoundary.markedIdealWithBoundaryIdentity_3 {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : MarkedIdealWithBoundary.SameNontrivialBoundary (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    MarkedIdealWithBoundary.SameNontrivialBoundary (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [MarkedIdealWithBoundary.sameNontrivialBoundary_iff] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, MarkedIdealWithBoundary.nontrivialPart_append, MarkedIdealWithBoundary.nontrivialPart_append,
    markedIdealWithBoundaryIdentity_4 h₁, markedIdealWithBoundaryIdentity_4 h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [MarkedIdealWithBoundary.sameNontrivialBoundary_iff]
    exact hA
  · simpa using hB

theorem MarkedIdealWithBoundary.notMarkedIdealWithBoundarySame {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ MarkedIdealWithBoundary.SameNontrivialBoundary ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro hEqImpl
  rw [MarkedIdealWithBoundary.sameNontrivialBoundary_iff] at hEqImpl
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, MarkedIdealWithBoundary.nontrivialPart_append, markedIdealWithBoundaryIdentity_4 h,
    markedIdealWithBoundaryIdentity_5] at hEqImpl
  have hlen := congrArg List.length hEqImpl
  simp [List.length_append] at hlen

end FunctorialResolution

end
