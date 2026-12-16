import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace FunctorialResolution

namespace SequenceOfBlowupsPullback

private theorem base_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eqToHom_base_trans {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eqToHom_base_self {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem inv_base_hom_baseImpl {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem eqToHom_base_mem_support_center {X : Scheme.{u}} (d : BlowupSequenceData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem projectionToBase_base_eqToHom_base {X : Scheme.{u}} (d : BlowupSequenceData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section NumberFieldFinrankCondition_27

private def mapOfLengthEqOne {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.toSequenceOfBlowupsAux.length → (t'.toSequenceOfBlowupsAux.schemeAt j ⟶ t.toSequenceOfBlowupsAux.schemeAt j)
  | 0, _ =>
      eqToHom (t'.toSequenceOfBlowups_schemeAt 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toSequenceOfBlowups_schemeAt 0).symm
  | 1, _ => eqToHom (t'.toSequenceOfBlowups_schemeAt 1) ≫ q ≫ eqToHom (t.toSequenceOfBlowups_schemeAt 1).symm
  | (_ + 2), h => absurd h (by rw [BlowupSequenceData.toSequenceOfBlowups_length, ht']; omega)

private theorem length_eq_of_length_eq_one {X Y : Scheme.{u}} (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.toSequenceOfBlowupsAux.length = t.toSequenceOfBlowupsAux.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.toSequenceOfBlowups_length, ht', ht]

private theorem lt_length_of_length_eq_one {X Y : Scheme.{u}} (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.toSequenceOfBlowupsAux.length → j < t.toSequenceOfBlowupsAux.length := by
  intro j hj
  rw [length_eq_of_length_eq_one t t' ht ht'] at hj
  exact hj

private theorem index_strictMono_of_length_eq_one {Y : Scheme.{u}} (t' : BlowupSequenceData Y)
    (hOneIdentity_28 : t'.length = 1) : ∀ j : ℕ, j < t'.toSequenceOfBlowupsAux.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem isPullback_of_length_eq_one {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.toSequenceOfBlowupsAux.length),
      IsPullback (mapOfLengthEqOne g t t' ht' q j hj) (t'.toSequenceOfBlowupsAux.objSpec j) (t.toSequenceOfBlowupsAux.objSpec j) g := by
  have hlen : t'.toSequenceOfBlowupsAux.length = 1 := by rw [BlowupSequenceData.toSequenceOfBlowups_length, ht']
  have hzeroImpl : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have hs0Impl : t'.toSequenceOfBlowupsAux.objSpec 0 = t'.isoZero.hom := by
    rw [BlowupSequenceData.toSequenceOfBlowups_projectionToBase, BlowupSequenceData.projectionToBase_zero_2]
  have hs0 : t.toSequenceOfBlowupsAux.objSpec 0 = t.isoZero.hom := by
    rw [BlowupSequenceData.toSequenceOfBlowups_projectionToBase, BlowupSequenceData.projectionToBase_zero_2]
  have hs1' : t'.toSequenceOfBlowupsAux.objSpec 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [BlowupSequenceData.toSequenceOfBlowups_projectionToBase]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [BlowupSequenceData.projIdentity_2, BlowupSequenceData.projectionToBase_zero_2]
  have hs1 : t.toSequenceOfBlowupsAux.objSpec 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [BlowupSequenceData.toSequenceOfBlowups_projectionToBase]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [BlowupSequenceData.projIdentity_2, BlowupSequenceData.projectionToBase_zero_2]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have hmapImpl : mapOfLengthEqOne g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.toSequenceOfBlowups_schemeAt 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [hmapImpl, hs0, hs0Impl]
    exact hzeroImpl
  · have hmapImpl : mapOfLengthEqOne g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.toSequenceOfBlowups_schemeAt 1).symm)).trans (Category.comp_id q)
    rw [hmapImpl, hs1, hs1']
    exact hq.paste_vert hzeroImpl

private theorem blowupMorphism_comp_of_length_eq_one {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toSequenceOfBlowupsAux.length),
      t'.toSequenceOfBlowupsAux.transitionMapSucc j ≫ mapOfLengthEqOne g t t' ht' q j (le_of_lt hj) =
        mapOfLengthEqOne g t t' ht' q (j + 1) hj ≫
          t.toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (index_strictMono_of_length_eq_one t' ht' j hj)) := by
  intro j hj
  have hlen : t'.toSequenceOfBlowupsAux.length = t'.length := t'.toSequenceOfBlowups_length
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.toSequenceOfBlowupsAux.transitionMapSucc 0 = t'.map 0 := t'.toSequenceOfBlowups_blowupMorphism 0
  have h2 : t.toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (index_strictMono_of_length_eq_one t' ht' 0 hj)) = t.map 0 :=
    (t.toSequenceOfBlowupsAux.blowupMorphism_eq_transitionMap 0).symm.trans (t.toSequenceOfBlowups_blowupMorphism 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem center_eq_comap_of_length_eq_one {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hcen : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toSequenceOfBlowupsAux.length),
      t'.toSequenceOfBlowupsAux.center j = (t.toSequenceOfBlowupsAux.center j).comap (mapOfLengthEqOne g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.toSequenceOfBlowupsAux.length = 1 := by rw [BlowupSequenceData.toSequenceOfBlowups_length, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hmapImpl : mapOfLengthEqOne g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toSequenceOfBlowups_schemeAt 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [hmapImpl, BlowupSequenceData.toSequenceOfBlowups_center, BlowupSequenceData.toSequenceOfBlowups_center]
  exact hcen

private theorem center_ne_top_of_length_eq_one {Y : Scheme.{u}} (t' : BlowupSequenceData Y)
    (ht' : t'.length = 1) (hNeInProof : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.toSequenceOfBlowupsAux.length → t'.toSequenceOfBlowupsAux.center j ≠ ⊤ := by
  have hlen : t'.toSequenceOfBlowupsAux.length = 1 := by rw [BlowupSequenceData.toSequenceOfBlowups_length, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [BlowupSequenceData.toSequenceOfBlowups_center]
  exact hNeInProof

private theorem disjoint_omitted_centers_of_length_eq_one {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (t' : BlowupSequenceData Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.toSequenceOfBlowupsAux.length → (∀ j : ℕ, j < t'.toSequenceOfBlowupsAux.length → j ≠ i) →
      ∀ z : ↥(t.toSequenceOfBlowupsAux.schemeAt i), z ∈ (t.toSequenceOfBlowupsAux.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toSequenceOfBlowupsAux.objSpec i).base z := by
  have hlen : t.toSequenceOfBlowupsAux.length = 1 := t.toSequenceOfBlowups_length.trans ht
  have hlen' : t'.toSequenceOfBlowupsAux.length = 1 := t'.toSequenceOfBlowups_length.trans ht'
  intro i hi hmiss
  have hi0Impl : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.toSequenceOfBlowupsAux.length := by omega
  exact absurd hi0Impl.symm (hmiss 0 h0)

def ofLengthOne {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) (t' : BlowupSequenceData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (hcen : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (hNeInProof : t'.center 0 ≠ ⊤) :
    SequenceOfBlowupsPullback g t'.toSequenceOfBlowupsAux t.toSequenceOfBlowupsAux where
  idx := fun j => j
  map := mapOfLengthEqOne g t t' ht' q
  idx_length := length_eq_of_length_eq_one t t' ht ht'
  idx_lt := lt_length_of_length_eq_one t t' ht ht'
  idx_strictMono := index_strictMono_of_length_eq_one t' ht'
  isPullback := isPullback_of_length_eq_one g t t' ht ht' q hq
  step := blowupMorphism_comp_of_length_eq_one g t t' ht ht' q hq
  center_comap := center_eq_comap_of_length_eq_one g t t' ht ht' q hcen
  center_ne_top := center_ne_top_of_length_eq_one t' ht' hNeInProof
  omitted := disjoint_omitted_centers_of_length_eq_one g t t' ht ht'

end NumberFieldFinrankCondition_27

theorem comap_eq_top_of_forall_support_not_mem_range {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (hmiss_2 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (hmiss_2 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section IsDisjointFromCenters

private def IsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem isIso_pullbackSnd_of_flat_of_disjoint {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : IsBlowupAlongIdealSheaf (t.map i) (t.center i) := t.isBlowup i hi
  have htop : (t.center i).comap u = ⊤ :=
    comap_eq_top_of_forall_support_not_mem_range g (t.proj i) (t.center i) (hmiss_2 i hi) u hu
  have hECImpl : IsLocallyGeneratedByNonZeroDivisor ((t.center i).comap u) := by
    rw [htop]
    exact isLocallyGeneratedByNonZeroDivisor_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique_lift Y u hECImpl
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hEC2 : IsLocallyGeneratedByNonZeroDivisor ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isLocallyGeneratedByNonZeroDivisor_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.hom_ext_of_comp_eq hEC2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def liftSuccOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := isIso_pullbackSnd_of_flat_of_disjoint g t hmiss_2 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem isPullback_liftSuccOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (liftSuccOfIsDisjointFromCenters g t hmiss_2 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := isIso_pullbackSnd_of_flat_of_disjoint g t hmiss_2 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have hpaste := hsq.paste_vert hu
  simp only [Category.comp_id] at hpaste
  rw [BlowupSequenceData.projIdentity_2]
  exact hpaste

private theorem isPullback_comp_isoObjZero_inv {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.projectionToBase_zero_2]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.projectionToBase_zero_2]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def liftOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, isPullback_comp_isoObjZero_inv g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let prevImpl_2 := liftOfIsDisjointFromCenters g t hmiss_2 i hi.le
      ⟨liftSuccOfIsDisjointFromCenters g t hmiss_2 i hi prevImpl_2.1 prevImpl_2.2, isPullback_liftSuccOfIsDisjointFromCenters g t hmiss_2 i hi prevImpl_2.1 prevImpl_2.2⟩

private noncomputable def liftToLastOfFlatOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) : Y ⟶ t.obj t.length :=
  (liftOfIsDisjointFromCenters g t hmiss_2 t.length le_rfl).1

private theorem schemeAt_eq_schemeAt_zero_of_length_eq_zero {Y : Scheme.{u}} (e : BlowupSequenceData Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.toSequenceOfBlowupsAux.length) : e.toSequenceOfBlowupsAux.schemeAt j = e.obj 0 := by
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.toSequenceOfBlowups_schemeAt 0

private noncomputable def mapToLastOfFlatOfLengthEqZero {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toSequenceOfBlowupsAux.length) : e.toSequenceOfBlowupsAux.schemeAt j ⟶ t.toSequenceOfBlowupsAux.schemeAt t.length :=
  eqToHom (schemeAt_eq_schemeAt_zero_of_length_eq_zero e he j hj) ≫ e.isoZero.hom ≫ liftToLastOfFlatOfIsDisjointFromCenters g t hmiss_2 ≫
    eqToHom (t.toSequenceOfBlowups_schemeAt t.length).symm

private theorem length_eq_toSequenceOfBlowups_length {X : Scheme.{u}} (t : BlowupSequenceData X) :
    t.length = t.toSequenceOfBlowupsAux.length := (t.toSequenceOfBlowups_length).symm

private theorem length_lt_toSequenceOfBlowups_length_of_lt {X Y : Scheme.{u}} (t : BlowupSequenceData X) (e : BlowupSequenceData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toSequenceOfBlowupsAux.length → t.length < t.toSequenceOfBlowupsAux.length := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem length_lt_length_of_lt_length_of_eq_zero {X Y : Scheme.{u}} (t : BlowupSequenceData X) (e : BlowupSequenceData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toSequenceOfBlowupsAux.length → t.length < t.length := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem isPullback_of_disjoint_centers {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toSequenceOfBlowupsAux.length),
      IsPullback (mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he j hj) (e.toSequenceOfBlowupsAux.objSpec j)
        (t.toSequenceOfBlowupsAux.objSpec t.length) g := by
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (liftToLastOfFlatOfIsDisjointFromCenters g t hmiss_2) (𝟙 Y) (t.proj t.length) g :=
    (liftOfIsDisjointFromCenters g t hmiss_2 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hmapImpl : mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he 0 hj = e.isoZero.hom ≫ liftToLastOfFlatOfIsDisjointFromCenters g t hmiss_2 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ liftToLastOfFlatOfIsDisjointFromCenters g t hmiss_2 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ liftToLastOfFlatOfIsDisjointFromCenters g t hmiss_2
    simp
  have hs : e.toSequenceOfBlowupsAux.objSpec 0 = e.isoZero.hom :=
    (e.toSequenceOfBlowups_projectionToBase 0).trans e.projectionToBase_zero_2
  have hf : t.toSequenceOfBlowupsAux.objSpec t.length = t.proj t.length := t.toSequenceOfBlowups_projectionToBase t.length
  rw [hmapImpl, hs, hf]
  exact hcomp

private theorem blowupMorphism_comp_of_disjoint_centers {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSequenceOfBlowupsAux.length),
      e.toSequenceOfBlowupsAux.transitionMapSucc j ≫ mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he j (le_of_lt hj) =
        mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he (j + 1) hj ≫
          t.toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (length_lt_length_of_lt_length_of_eq_zero t e he j hj)) := by
  intro j hj
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem center_eq_comap_lastCenter_of_disjoint_of_flat {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X) (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSequenceOfBlowupsAux.length),
      e.toSequenceOfBlowupsAux.center j =
        (t.toSequenceOfBlowupsAux.center t.length).comap (mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he j (le_of_lt hj)) := by
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem center_ne_top_of_length_eq_zero {Y : Scheme.{u}} (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.toSequenceOfBlowupsAux.length → e.toSequenceOfBlowupsAux.center j ≠ ⊤ := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem disjoint_omitted_centers_of_disjoint_centers {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (injectiveInProof_273 : e.length = 0) :
    ∀ i : ℕ, i < t.toSequenceOfBlowupsAux.length → (∀ j : ℕ, j < e.toSequenceOfBlowupsAux.length → t.length ≠ i) →
      ∀ z : ↥(t.toSequenceOfBlowupsAux.schemeAt i), z ∈ (t.toSequenceOfBlowupsAux.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toSequenceOfBlowupsAux.objSpec i).base z := by
  intro i hi eqToHomInProof_4 z hz x'
  have hi' : i < t.length := by
    rwa [BlowupSequenceData.toSequenceOfBlowups_length] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [BlowupSequenceData.toSequenceOfBlowups_center] at hz
  have hNeInProof := hmiss_2 i hi' z hz' x'
  rwa [BlowupSequenceData.toSequenceOfBlowups_projectionToBase]

noncomputable def ofCentersMissImage {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X)
    (hmiss_2 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : BlowupSequenceData Y) (he : e.length = 0) :
    SequenceOfBlowupsPullback g e.toSequenceOfBlowupsAux t.toSequenceOfBlowupsAux where
  idx := fun _ => t.length
  map := mapToLastOfFlatOfLengthEqZero g t hmiss_2 e he
  idx_length := length_eq_toSequenceOfBlowups_length t
  idx_lt := length_lt_toSequenceOfBlowups_length_of_lt t e he
  idx_strictMono := length_lt_length_of_lt_length_of_eq_zero t e he
  isPullback := isPullback_of_disjoint_centers g t hmiss_2 e he
  step := blowupMorphism_comp_of_disjoint_centers g t hmiss_2 e he
  center_comap := center_eq_comap_lastCenter_of_disjoint_of_flat g t hmiss_2 e he
  center_ne_top := center_ne_top_of_length_eq_zero e he
  omitted := disjoint_omitted_centers_of_disjoint_centers g t hmiss_2 e he

end IsDisjointFromCenters

section Tail

private theorem schemeAt_eq_schemeAt_append {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toSequenceOfBlowupsAux.length) :
    s'.toSequenceOfBlowupsAux.schemeAt j = (s'.appendImpl n).toSequenceOfBlowupsAux.schemeAt j := by
  rw [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  rw [BlowupSequenceData.toSequenceOfBlowups_schemeAt s' j, BlowupSequenceData.toSequenceOfBlowups_schemeAt (s'.appendImpl n) j,
    BlowupSequenceData.append_schemeAt_of_le_length s' n hj]

private theorem le_length_append_of_length_eq_zero {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.toSequenceOfBlowupsAux.length) :
    j ≤ (s'.appendImpl n).toSequenceOfBlowupsAux.length := by
  rw [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
  omega

private noncomputable def mapOfAppendLengthEqZero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) (j : ℕ) (hj : j ≤ s'.toSequenceOfBlowupsAux.length) :
    s'.toSequenceOfBlowupsAux.schemeAt j ⟶ s.schemeAt (c.idx j) :=
  eqToHom (schemeAt_eq_schemeAt_append s' n j hj) ≫ c.map j (le_length_append_of_length_eq_zero s' n hn j hj)

private theorem index_length_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) : c.idx s'.toSequenceOfBlowupsAux.length = s.length := by
  have h1 : (s'.appendImpl n).toSequenceOfBlowupsAux.length = s'.toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
    omega
  rw [← h1]
  exact c.idx_length

private theorem index_lt_length_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ j : ℕ, j < s'.toSequenceOfBlowupsAux.length → c.idx j < s.length := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  have h : j < (s'.appendImpl n).toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
    omega
  exact c.idx_lt j h

private theorem index_lt_index_succ_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ j : ℕ, j < s'.toSequenceOfBlowupsAux.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  refine c.idx_strictMono j ?_
  rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
  omega

private theorem eqToHom_comp_eqToHom_comp_eq {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem eqToHom_comp_append_projectionToBase {X' : Scheme.{u}} (s' : BlowupSequenceData X')
    (n : BlowupSequenceData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toSequenceOfBlowupsAux.length) :
    eqToHom (schemeAt_eq_schemeAt_append s' n j hj) ≫ (s'.appendImpl n).toSequenceOfBlowupsAux.objSpec j = s'.toSequenceOfBlowupsAux.objSpec j := by
  have hjl : j ≤ s'.length := by rwa [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  have h1 : (s'.appendImpl n).toSequenceOfBlowupsAux.objSpec j = (s'.appendImpl n).proj j :=
    BlowupSequenceData.toSequenceOfBlowups_projectionToBase (s'.appendImpl n) j
  have h2 : s'.toSequenceOfBlowupsAux.objSpec j = s'.proj j := BlowupSequenceData.toSequenceOfBlowups_projectionToBase s' j
  rw [h1, h2, BlowupSequenceData.projectionToBase_append_of_le_length s' n hjl]
  exact eqToHom_comp_eqToHom_comp_eq _ _ _

private theorem isPullback_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ (j : ℕ) (hj : j ≤ s'.toSequenceOfBlowupsAux.length),
      IsPullback (mapOfAppendLengthEqZero φ s' s n hn c j hj) (s'.toSequenceOfBlowupsAux.objSpec j) (s.objSpec (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (le_length_append_of_length_eq_zero s' n hn j hj)
  have hsq : CommSq (eqToHom (schemeAt_eq_schemeAt_append s' n j hj)) (s'.toSequenceOfBlowupsAux.objSpec j)
      ((s'.appendImpl n).toSequenceOfBlowupsAux.objSpec j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact eqToHom_comp_append_projectionToBase s' n j hj
  have hiso : IsPullback (eqToHom (schemeAt_eq_schemeAt_append s' n j hj)) (s'.toSequenceOfBlowupsAux.objSpec j)
      ((s'.appendImpl n).toSequenceOfBlowupsAux.objSpec j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have hpaste := hiso.paste_horiz hc
  rw [Category.id_comp] at hpaste
  exact hpaste

private theorem comp_eqToHom_eq_eqToHom_comp {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem blowupMorphism_comp_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ (j : ℕ) (hj : j < s'.toSequenceOfBlowupsAux.length),
      s'.toSequenceOfBlowupsAux.transitionMapSucc j ≫ mapOfAppendLengthEqZero φ s' s n hn c j (le_of_lt hj) =
        mapOfAppendLengthEqZero φ s' s n hn c (j + 1) hj ≫
          s.transitionMapImpl (le_of_lt (index_lt_index_succ_of_append_length_eq_zero φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  have hjc : j < (s'.appendImpl n).toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
    omega
  have hkeyImpl : s'.toSequenceOfBlowupsAux.transitionMapSucc j ≫ eqToHom (schemeAt_eq_schemeAt_append s' n j (le_of_lt hj)) =
      eqToHom (schemeAt_eq_schemeAt_append s' n (j + 1) hj) ≫ (s'.appendImpl n).toSequenceOfBlowupsAux.transitionMapSucc j := by
    refine comp_eqToHom_eq_eqToHom_comp (s'.toSequenceOfBlowupsAux.transitionMapSucc j) ((s'.appendImpl n).toSequenceOfBlowupsAux.transitionMapSucc j)
      (schemeAt_eq_schemeAt_append s' n (j + 1) hj) (schemeAt_eq_schemeAt_append s' n j (le_of_lt hj)) ?_
    rw [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.toSequenceOfBlowups_blowupMorphism]
    exact BlowupSequenceData.append_blowupMorphism_of_lt_length s' n hjl
  have hstepImpl : (s'.appendImpl n).toSequenceOfBlowupsAux.transitionMapSucc j ≫ c.map j (le_length_append_of_length_eq_zero s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (le_length_append_of_length_eq_zero s' n hn (j + 1) hj) ≫
        s.transitionMapImpl (le_of_lt (index_lt_index_succ_of_append_length_eq_zero φ s' s n hn c j hj)) := c.step j hjc
  show s'.toSequenceOfBlowupsAux.transitionMapSucc j ≫
      eqToHom (schemeAt_eq_schemeAt_append s' n j (le_of_lt hj)) ≫ c.map j (le_length_append_of_length_eq_zero s' n hn j (le_of_lt hj)) =
    (eqToHom (schemeAt_eq_schemeAt_append s' n (j + 1) hj) ≫ c.map (j + 1) (le_length_append_of_length_eq_zero s' n hn (j + 1) hj)) ≫
      s.transitionMapImpl (le_of_lt (index_lt_index_succ_of_append_length_eq_zero φ s' s n hn c j hj))
  rw [← Category.assoc, hkeyImpl, Category.assoc, hstepImpl, Category.assoc]

private theorem comap_eqToHom_comap_eqToHom {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem center_eq_comap_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ (j : ℕ) (hj : j < s'.toSequenceOfBlowupsAux.length),
      s'.toSequenceOfBlowupsAux.center j = (s.center (c.idx j)).comap (mapOfAppendLengthEqZero φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  have hj' : j < (s'.appendImpl n).toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
    omega
  have hc : (s'.appendImpl n).toSequenceOfBlowupsAux.center j =
      (s.center (c.idx j)).comap (c.map j (le_length_append_of_length_eq_zero s' n hn j (le_of_lt hj))) :=
    c.center_comap j hj'
  show s'.toSequenceOfBlowupsAux.center j =
      (s.center (c.idx j)).comap
        (eqToHom (schemeAt_eq_schemeAt_append s' n j (le_of_lt hj)) ≫ c.map j (le_length_append_of_length_eq_zero s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, BlowupSequenceData.toSequenceOfBlowups_center s' j,
    BlowupSequenceData.toSequenceOfBlowups_center (s'.appendImpl n) j, BlowupSequenceData.append_center_of_lt_length s' n hjl]
  exact (comap_eqToHom_comap_eqToHom _ _ _).symm

private theorem center_ne_top_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ j : ℕ, j < s'.toSequenceOfBlowupsAux.length → s'.toSequenceOfBlowupsAux.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupSequenceData.toSequenceOfBlowups_length] at hj
  have hjc : j < (s'.appendImpl n).toSequenceOfBlowupsAux.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn]
    omega
  have hNeInProof := c.center_ne_top j hjc
  rw [BlowupSequenceData.toSequenceOfBlowups_center, BlowupSequenceData.append_center_of_lt_length s' n hjl] at hNeInProof
  rw [BlowupSequenceData.toSequenceOfBlowups_center]
  intro htop
  rw [htop] at hNeInProof
  exact hNeInProof (Scheme.IdealSheafData.comap_top _)

private theorem disjoint_omitted_centers_of_append_length_eq_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.toSequenceOfBlowupsAux.length → c.idx j ≠ i) →
      ∀ z : ↥(s.schemeAt i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.objSpec i).base z := by
  intro i hi hmiss
  refine c.omitted i hi ?_
  intro j hj
  refine hmiss j ?_
  rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.append_lengthImpl, hn] at hj
  rw [BlowupSequenceData.toSequenceOfBlowups_length]
  omega

noncomputable def ofConcatLengthZero {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : SequenceOfBlowups X) (n : BlowupSequenceData (s'.obj s'.length)) (hn : n.length = 0)
    (c : SequenceOfBlowupsPullback φ (s'.appendImpl n).toSequenceOfBlowupsAux s) :
    SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux s where
  idx := c.idx
  map := mapOfAppendLengthEqZero φ s' s n hn c
  idx_length := index_length_of_append_length_eq_zero φ s' s n hn c
  idx_lt := index_lt_length_of_append_length_eq_zero φ s' s n hn c
  idx_strictMono := index_lt_index_succ_of_append_length_eq_zero φ s' s n hn c
  isPullback := isPullback_of_append_length_eq_zero φ s' s n hn c
  step := blowupMorphism_comp_of_append_length_eq_zero φ s' s n hn c
  center_comap := center_eq_comap_of_append_length_eq_zero φ s' s n hn c
  center_ne_top := center_ne_top_of_append_length_eq_zero φ s' s n hn c
  omitted := disjoint_omitted_centers_of_append_length_eq_zero φ s' s n hn c

end Tail

section Lifts

theorem isIso_pullback_snd_of_comap_eq_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : IsBlowupAlongIdealSheaf π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have hECImpl : IsLocallyGeneratedByNonZeroDivisor (I.comap u) := by
    rw [htop]
    exact isLocallyGeneratedByNonZeroDivisor_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique_lift Y u hECImpl
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hEC2 : IsLocallyGeneratedByNonZeroDivisor (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isLocallyGeneratedByNonZeroDivisor_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.hom_ext_of_comp_eq hEC2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem exists_lift_of_comap_eq_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : IsBlowupAlongIdealSheaf π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := isIso_pullback_snd_of_comap_eq_top hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem exists_lift_succ_of_comap_center_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : BlowupSequenceData X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, hvImpl, hvc⟩ := exists_lift_of_comap_eq_top (t.isBlowup i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have hpaste := hvImpl.paste_vert hu
  simp only [Category.comp_id] at hpaste
  rw [BlowupSequenceData.projIdentity_2]
  exact hpaste

theorem exists_lift_of_forall_comap_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, isPullback_comp_isoObjZero_inv g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, hvImpl, -⟩ :=
        exists_lift_succ_of_comap_center_eq_top g t i hi' u hu (h i hi' u hu)
      exact ⟨v, hvImpl⟩

theorem objIsPullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupSequenceData X)
    (hmiss_2 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(liftOfIsDisjointFromCenters g t hmiss_2 i hi).1, (liftOfIsDisjointFromCenters g t hmiss_2 i hi).2⟩

theorem baseDistinct {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((base_comp_apply hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.mem_support_comap.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have hmemImpl : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at hmemImpl
  simp at hmemImpl

theorem centerNeProj_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact baseDistinct g (t.proj i) (t.center i) u hu htop

theorem centerNeProj {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine centerNeProj_2 g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := exists_lift_of_forall_comap_eq_top g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section SequenceOfBlowupsPullback_2

private theorem exists_mem_support_center_append {X : Scheme.{u}} (s : BlowupSequenceData X)
    (n : BlowupSequenceData (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.appendImpl n).obj (s.length + i)),
        z' ∈ ((s.appendImpl n).center (s.length + i)).support ∧
          ((s.appendImpl n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hiposImpl
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.appendImpl n).obj s.length = s.obj s.length :=
      BlowupSequenceData.append_schemeAt_of_le_length s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [BlowupSequenceData.append_center_length]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [eqToHom_base_trans, eqToHom_base_self]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [inv_base_hom_baseImpl]
      exact hz
    · rw [BlowupSequenceData.projectionToBase_append_of_le_length s n (le_refl s.length), base_comp_apply,
        eqToHom_base_trans, eqToHom_base_self, BlowupSequenceData.projectionToBase_zero_2]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.appendImpl n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := BlowupSequenceData.append_schemeAt_of_length_lt s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.appendImpl n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [BlowupSequenceData.append_center_of_length_lt s n hgt]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [eqToHom_base_trans]
      exact eqToHom_base_mem_support_center n hsub.symm _ z hz
    · rw [BlowupSequenceData.projectionToBase_append_of_length_lt s n hgt, base_comp_apply, base_comp_apply,
        eqToHom_base_trans, projectionToBase_base_eqToHom_base n hsub.symm]

private theorem disjoint_centers_lastMap_of_append {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.appendImpl n).obj i), z ∈ ((s.appendImpl n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.appendImpl n).proj i).base z) :
    IsDisjointFromCenters c.lastMap n := by
  intro i hi z hz y hyeq
  obtain ⟨z', hz', hp⟩ := exists_mem_support_center_append s n i z hz
  have hst : s.toSequenceOfBlowupsAux.objSpec s.toSequenceOfBlowupsAux.length = s.proj s.length :=
    BlowupSequenceData.toSequenceOfBlowups_projectionToBase s s.length
  have hw : c.lastMap ≫ s.toSequenceOfBlowupsAux.objSpec s.toSequenceOfBlowupsAux.length
      = s'.toSequenceOfBlowupsAux.objSpec s'.toSequenceOfBlowupsAux.length ≫ φ := c.isPullback_lastMap.w
  have h0 := congrArg (fun f : s'.toSequenceOfBlowupsAux.schemeAt s'.toSequenceOfBlowupsAux.length ⟶ X => f.base y) hw
  have hA := base_comp_apply c.lastMap (s.toSequenceOfBlowupsAux.objSpec s.toSequenceOfBlowupsAux.length) y
  have hB := base_comp_apply (s'.toSequenceOfBlowupsAux.objSpec s'.toSequenceOfBlowupsAux.length) φ y
  have h1 : (s.toSequenceOfBlowupsAux.objSpec s.toSequenceOfBlowupsAux.length).base (c.lastMap.base y)
      = φ.base ((s'.toSequenceOfBlowupsAux.objSpec s'.toSequenceOfBlowupsAux.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.toSequenceOfBlowupsAux.objSpec s.toSequenceOfBlowupsAux.length).base (c.lastMap.base y)
      = (s.proj s.length).base (c.lastMap.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.lastMap.base y)) hst
  refine hmiss (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.toSequenceOfBlowupsAux.objSpec s'.toSequenceOfBlowupsAux.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) hyeq).trans hp.symm)

private theorem exists_lift_schemeAt_length_of_disjoint_centers {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  exists_lift_of_forall_comap_eq_top g t
    (fun i hi u hu => comap_eq_top_of_forall_support_not_mem_range g (t.proj i) (t.center i) (hmiss_2 i hi) u hu)
    t.length le_rfl

private noncomputable def chosenLiftToLastOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) : Y ⟶ t.obj t.length :=
  (exists_lift_schemeAt_length_of_disjoint_centers g t hmiss_2).choose

private theorem isPullback_chosenLiftToLastOfIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) :
    IsPullback (chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2) (𝟙 Y) (t.proj t.length) g :=
  (exists_lift_schemeAt_length_of_disjoint_centers g t hmiss_2).choose_spec

private noncomputable def mapToLastOfLengthEqZero {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toSequenceOfBlowupsAux.length) : e.toSequenceOfBlowupsAux.schemeAt j ⟶ t.toSequenceOfBlowupsAux.schemeAt t.length :=
  eqToHom (schemeAt_eq_schemeAt_zero_of_length_eq_zero e he j hj) ≫ e.isoZero.hom ≫ chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2 ≫
    eqToHom (t.toSequenceOfBlowups_schemeAt t.length).symm

private theorem isPullback_mapToLastOfLengthEqZero {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toSequenceOfBlowupsAux.length),
      IsPullback (mapToLastOfLengthEqZero g t hmiss_2 e he j hj) (e.toSequenceOfBlowupsAux.objSpec j)
        (t.toSequenceOfBlowupsAux.objSpec t.length) g := by
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2) (𝟙 Y) (t.proj t.length) g :=
    isPullback_chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hmapImpl : mapToLastOfLengthEqZero g t hmiss_2 e he 0 hj =
      e.isoZero.hom ≫ chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ chosenLiftToLastOfIsDisjointFromCenters g t hmiss_2
    simp
  have hs : e.toSequenceOfBlowupsAux.objSpec 0 = e.isoZero.hom :=
    (e.toSequenceOfBlowups_projectionToBase 0).trans e.projectionToBase_zero_2
  have hf : t.toSequenceOfBlowupsAux.objSpec t.length = t.proj t.length := t.toSequenceOfBlowups_projectionToBase t.length
  rw [hmapImpl, hs, hf]
  exact hcomp

private theorem blowupMorphism_comp_mapToLastOfLengthEqZero {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSequenceOfBlowupsAux.length),
      e.toSequenceOfBlowupsAux.transitionMapSucc j ≫ mapToLastOfLengthEqZero g t hmiss_2 e he j (le_of_lt hj) =
        mapToLastOfLengthEqZero g t hmiss_2 e he (j + 1) hj ≫
          t.toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (length_lt_length_of_lt_length_of_eq_zero t e he j hj)) := by
  intro j hj
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem center_eq_comap_lastCenter_of_disjoint {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSequenceOfBlowupsAux.length),
      e.toSequenceOfBlowupsAux.center j =
        (t.toSequenceOfBlowupsAux.center t.length).comap (mapToLastOfLengthEqZero g t hmiss_2 e he j (le_of_lt hj)) := by
  have hlen : e.toSequenceOfBlowupsAux.length = 0 := e.toSequenceOfBlowups_length.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def ofIsDisjointFromCenters {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupSequenceData X)
    (hmiss_2 : IsDisjointFromCenters g t) (e : BlowupSequenceData Y) (he : e.length = 0) :
    SequenceOfBlowupsPullback g e.toSequenceOfBlowupsAux t.toSequenceOfBlowupsAux where
  idx := fun _ => t.length
  map := mapToLastOfLengthEqZero g t hmiss_2 e he
  idx_length := length_eq_toSequenceOfBlowups_length t
  idx_lt := length_lt_toSequenceOfBlowups_length_of_lt t e he
  idx_strictMono := length_lt_length_of_lt_length_of_eq_zero t e he
  isPullback := isPullback_mapToLastOfLengthEqZero g t hmiss_2 e he
  step := blowupMorphism_comp_mapToLastOfLengthEqZero g t hmiss_2 e he
  center_comap := center_eq_comap_lastCenter_of_disjoint g t hmiss_2 e he
  center_ne_top := center_ne_top_of_length_eq_zero e he
  omitted := disjoint_omitted_centers_of_disjoint_centers g t hmiss_2 e he

theorem nonempty_append_of_disjoint_centers {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.appendImpl n).obj i), z ∈ ((s.appendImpl n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.appendImpl n).proj i).base z) :
    Nonempty (SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux (s.appendImpl n).toSequenceOfBlowupsAux) := by
  have hmiss_2 : IsDisjointFromCenters c.lastMap n := disjoint_centers_lastMap_of_append φ s' s n c hmiss
  have hE : (emptyBlowupSequenceData (s'.obj s'.length)).length = 0 :=
    emptyBlowupSequenceData_length (s'.obj s'.length)
  have e₀ : SequenceOfBlowupsPullback c.lastMap (emptyBlowupSequenceData (s'.obj s'.length)).toSequenceOfBlowupsAux n.toSequenceOfBlowupsAux :=
    ofIsDisjointFromCenters c.lastMap n hmiss_2 (emptyBlowupSequenceData (s'.obj s'.length)) hE
  exact ⟨ofConcatLengthZero φ s' (s.appendImpl n).toSequenceOfBlowupsAux (emptyBlowupSequenceData (s'.obj s'.length)) hE
    (SequenceOfBlowupsPullback.appendImpl s n s' (emptyBlowupSequenceData (s'.obj s'.length)) c e₀)⟩

noncomputable def sequenceOfBlowupsPullbackTo_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequenceData X')
    (s : BlowupSequenceData X) (n : BlowupSequenceData (s.obj s.length))
    (c : SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux s.toSequenceOfBlowupsAux)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.appendImpl n).obj i), z ∈ ((s.appendImpl n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.appendImpl n).proj i).base z) :
    SequenceOfBlowupsPullback φ s'.toSequenceOfBlowupsAux (s.appendImpl n).toSequenceOfBlowupsAux :=
  (nonempty_append_of_disjoint_centers φ s' s n c hmiss).some

end SequenceOfBlowupsPullback_2

end SequenceOfBlowupsPullback

end FunctorialResolution

end
